import Hirsch13.Geometry.SupportingFaces
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace Hirsch13.Geometry

/-- A nonzero real functional constant on five independent points has exactly
their four-dimensional difference span as its kernel. -/
theorem kernel_eq_vectorSpan_five (p : Fin 5 → Vec 5) (hp : AffineIndependent ℝ p)
    (f : Vec 5 →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) (hc : ∀ i, f (p i) = c) :
    LinearMap.ker f = vectorSpan ℝ (Set.range p) := by
  have hle : vectorSpan ℝ (Set.range p) ≤ LinearMap.ker f := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ p (0 : Fin 5)]
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    change f (p i - p 0) = 0
    rw [map_sub, hc, hc, sub_self]
  have hker : Module.finrank ℝ (LinearMap.ker f) = 4 := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hf), finrank_top,
      Module.finrank_self] at h
    change 1 + Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (Fin 5 → ℝ) at h
    rw [Module.finrank_fintype_fun_eq_card] at h
    norm_num at h
    omega
  have hspan : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = 4 :=
    hp.finrank_vectorSpan (by rfl)
  exact (Submodule.eq_of_le_of_finrank_eq hle (hspan.trans hker.symm)).symm

theorem hyperplanes_eq_of_five_affineIndependent
    (p : Fin 5 → Vec 5) (hp : AffineIndependent ℝ p)
    (f g : Vec 5 →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hg : g ≠ 0)
    (c d : ℝ) (hc : ∀ i, f (p i) = c) (hd : ∀ i, g (p i) = d) :
    {x | f x = c} = {x | g x = d} := by
  have hker : LinearMap.ker f = LinearMap.ker g :=
    (kernel_eq_vectorSpan_five p hp f hf c hc).trans
      (kernel_eq_vectorSpan_five p hp g hg d hd).symm
  ext x
  constructor
  · intro hx
    have hk : x - p 0 ∈ LinearMap.ker f := by
      change f (x - p 0) = 0
      rw [map_sub, hx, hc, sub_self]
    rw [hker] at hk
    change g (x - p 0) = 0 at hk
    rw [map_sub, hd] at hk
    exact sub_eq_zero.mp hk
  · intro hx
    have hk : x - p 0 ∈ LinearMap.ker g := by
      change g (x - p 0) = 0
      rw [map_sub, hx, hd, sub_self]
    rw [← hker] at hk
    change f (x - p 0) = 0 at hk
    rw [map_sub, hc] at hk
    exact sub_eq_zero.mp hk

theorem proportional_of_equal_kernels {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hker : LinearMap.ker f = LinearMap.ker g) :
    ∃ r : ℝ, r ≠ 0 ∧ g = r • f := by
  obtain ⟨z, hz⟩ := LinearMap.surjective hf 1
  refine ⟨g z, ?_, ?_⟩
  · intro hzero
    have hzker : z ∈ LinearMap.ker g := hzero
    rw [← hker] at hzker
    change f z = 0 at hzker
    rw [hz] at hzker
    exact one_ne_zero hzker
  · ext x
    have hk : x - f x • z ∈ LinearMap.ker f := by
      change f (x - f x • z) = 0
      simp [hz]
    rw [hker] at hk
    change g (x - f x • z) = 0 at hk
    simp only [map_sub, map_smul, smul_eq_mul] at hk
    change g x = g z * f x
    rw [← mul_comm (f x) (g z)]
    exact sub_eq_zero.mp hk

theorem defining_functionals_proportional
    (p : Fin 5 → Vec 5) (hp : AffineIndependent ℝ p)
    (f g : Vec 5 →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hg : g ≠ 0)
    (c d : ℝ) (hc : ∀ i, f (p i) = c) (hd : ∀ i, g (p i) = d) :
    ∃ r : ℝ, r ≠ 0 ∧ g = r • f ∧ d = r * c := by
  obtain ⟨r, hr, he⟩ := proportional_of_equal_kernels f g hf
    ((kernel_eq_vectorSpan_five p hp f hf c hc).trans
      (kernel_eq_vectorSpan_five p hp g hg d hd).symm)
  refine ⟨r, hr, he, ?_⟩
  have h := congrArg (fun l : Vec 5 →ₗ[ℝ] ℝ => l (p 0)) he
  simpa [hc, hd] using h

theorem dotLinear_injective {d : ℕ} : Function.Injective (dotLinear (d := d)) := by
  intro a b h
  ext i
  have hi := congrArg (fun f : Vec d →ₗ[ℝ] ℝ => f (Pi.single i 1)) h
  simpa [dotLinear, dot, Pi.single_apply] using hi

theorem dotLinear_smul {d : ℕ} (r : ℝ) (a : Vec d) :
    dotLinear (r • a) = r • dotLinear a := by
  ext x
  simp [dotLinear, dot, Finset.mul_sum, mul_assoc]

theorem dotLinear_ne_zero {d : ℕ} {a : Vec d} (ha : a ≠ 0) : dotLinear a ≠ 0 := by
  intro h
  apply ha
  apply dotLinear_injective
  calc
    dotLinear a = 0 := h
    _ = dotLinear 0 := by ext x; simp [dotLinear, dot]

theorem defining_normals_proportional
    (p : Fin 5 → Vec 5) (hp : AffineIndependent ℝ p)
    (a b : Vec 5) (ha : a ≠ 0) (hb : b ≠ 0)
    (c d : ℝ) (hc : ∀ i, dot a (p i) = c) (hd : ∀ i, dot b (p i) = d) :
    ∃ r : ℝ, r ≠ 0 ∧ b = r • a ∧ d = r * c := by
  obtain ⟨r, hr, he, hoffset⟩ := defining_functionals_proportional p hp
    (dotLinear a) (dotLinear b) (dotLinear_ne_zero ha) (dotLinear_ne_zero hb) c d hc hd
  refine ⟨r, hr, dotLinear_injective ?_, hoffset⟩
  rw [dotLinear_smul]
  exact he

end Hirsch13.Geometry
