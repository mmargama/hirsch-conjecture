import Hirsch13.Certificates.Check
import Hirsch13.Geometry.AffineCertificates

noncomputable section
namespace Hirsch13.Certificates
open Hirsch13.Geometry
set_option maxRecDepth 8192

def hullOf (V : Vertices) : Polytope 5 := by
  classical
  exact ⟨Finset.univ.image (fun i => castPoint (V i))⟩

theorem generator_mem_hull (V : Vertices) (i : Fin 18) : castPoint (V i) ∈ (hullOf V).carrier :=
  subset_convexHull ℝ _ (by
    classical
    simp [hullOf])

theorem cast_intDot (a b : IntVec) :
    dot (castPoint a) (castPoint b) = (intDot a b : ℝ) := by
  simp [dot, castPoint, intDot, Int.cast_sum, Int.cast_mul]

theorem castPoint_ne_zero {a : IntVec} (ha : a ≠ 0) : castPoint a ≠ 0 := by
  intro h
  apply ha
  ext j
  have hj := congrFun h j
  change (a j : ℝ) = 0 at hj
  exact_mod_cast hj

def faceOf (V : Vertices) (f : FacetCertificate) : Set (Vec 5) :=
  (hullOf V).carrier ∩ {x | dot (castPoint f.normal) x = (f.offset : ℝ)}

theorem facet_basis_affineIndependent (V : Vertices) (f : FacetCertificate)
    (h : ValidFacet V f) :
    AffineIndependent ℝ (fun j => castPoint (V (f.basis j))) := by
  apply affineIndependent_of_integer_minor (n := 4) (d := 5) _ f.columns
  change (facetMinor V f).det ≠ 0
  rw [h.2.2.2.1]
  exact h.2.2.2.2

theorem fullDimension_sound (V : Vertices) (c : FullDimensionCertificate)
    (h : ValidFullDimension V c) : (hullOf V).FullDimensional := by
  have hdet : (differenceMinor (n := 5) (d := 5) (fun i => V (c.indices i)) id).det ≠ 0 := by
    change (fullMinor V c).det ≠ 0
    rw [h.1]
    exact h.2
  have hi := affineIndependent_of_integer_minor (n := 5) (d := 5) (fun i => V (c.indices i)) id hdet
  have hspan : affineSpan ℝ (Set.range (fun i => castPoint (V (c.indices i)))) = ⊤ :=
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      change 6 = Module.finrank ℝ (Fin 5 → ℝ) + 1
      rw [Module.finrank_fintype_fun_eq_card]
      rfl)
  apply top_unique
  rw [← hspan]
  apply affineSpan_mono ℝ
  rintro x ⟨i, rfl⟩
  exact generator_mem_hull V (c.indices i)

theorem facet_sound (V : Vertices) (f : FacetCertificate) (h : ValidFacet V f) :
    (hullOf V).IsFacet (faceOf V f) := by
  let a := castPoint f.normal
  let p : Fin 5 → Vec 5 := fun j => castPoint (V (f.basis j))
  let l := dotLinear a
  have hn : a ≠ 0 := castPoint_ne_zero h.1
  have hbound : ∀ i, dot a (castPoint (V i)) ≤ (f.offset : ℝ) := by
    intro i
    rw [cast_intDot]
    exact_mod_cast (h.2.1 i).1
  have hbasis : ∀ j, dot a (p j) = (f.offset : ℝ) := by
    intro j
    change dot (castPoint f.normal) (castPoint (V (f.basis j))) = _
    rw [cast_intDot]
    exact_mod_cast (h.2.1 (f.basis j)).2.mpr (h.2.2.1 j)
  have hp : ∀ j, p j ∈ faceOf V f := by
    intro j
    exact ⟨generator_mem_hull V (f.basis j), hbasis j⟩
  have hi : AffineIndependent ℝ p :=
    facet_basis_affineIndependent V f h
  have hkernel : LinearMap.ker l = vectorSpan ℝ (Set.range p) :=
    kernel_eq_vectorSpan_five p hi l (dotLinear_ne_zero hn) (f.offset : ℝ) hbasis
  have hupper : vectorSpan ℝ (faceOf V f) ≤ LinearMap.ker l := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (hp 0)]
    apply Submodule.span_le.mpr
    rintro x ⟨y, hy, rfl⟩
    change l (y - p 0) = 0
    rw [map_sub]
    change dot a y - dot a (p 0) = 0
    rw [hy.2, hbasis, sub_self]
  have hlower : vectorSpan ℝ (Set.range p) ≤ vectorSpan ℝ (faceOf V f) :=
    vectorSpan_mono ℝ (by rintro x ⟨j, rfl⟩; exact hp j)
  have hspan : vectorSpan ℝ (faceOf V f) = vectorSpan ℝ (Set.range p) :=
    le_antisymm (hkernel ▸ hupper) hlower
  have hd : Module.finrank ℝ (vectorSpan ℝ (faceOf V f)) = 4 := by
    rw [hspan]
    exact hi.finrank_vectorSpan (by rfl)
  refine ⟨by decide, ⟨p 0, hp 0⟩, ?_, hd⟩
  let lc : Vec 5 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
  have hgen : ∀ x ∈ ((hullOf V).generators : Set (Vec 5)), lc x ≤ (f.offset : ℝ) := by
    intro x hx
    classical
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hbound i
  exact support_isExposed ((hullOf V).generators : Set (Vec 5)) lc (f.offset : ℝ) hgen

theorem generator_mem_face_iff (V : Vertices) (f : FacetCertificate) (h : ValidFacet V f)
    (i : Fin 18) : castPoint (V i) ∈ faceOf V f ↔ i ∈ f.members := by
  change (castPoint (V i) ∈ (hullOf V).carrier ∧
    dot (castPoint f.normal) (castPoint (V i)) = (f.offset : ℝ)) ↔ i ∈ f.members
  rw [and_iff_right (generator_mem_hull V i), cast_intDot, Int.cast_inj]
  exact (h.2.1 i).2

end Hirsch13.Certificates
