import Hirsch13.Geometry.Faces
import Hirsch13.Geometry.SupportTilt
import Hirsch13.Geometry.Hyperplanes

namespace Hirsch13.Geometry

theorem nonzero_not_constant_on_generators {d : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) (f : Vec d →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) :
    ∃ q ∈ P.generators, f q ≠ c := by
  classical
  by_contra hn
  push_neg at hn
  have hspan : affineSpan ℝ (P.generators : Set (Vec d)) = ⊤ := by
    rw [← affineSpan_convexHull]
    exact hP
  have hne : (P.generators : Set (Vec d)).Nonempty := by
    apply (affineSpan_nonempty ℝ).mp
    rw [hspan]
    exact ⟨0, by simp⟩
  have hle := support_vectorSpan_le_ker (P.generators : Set (Vec d)) hne f c hn
  rw [← direction_affineSpan, hspan, AffineSubspace.direction_top] at hle
  apply hf
  exact LinearMap.ker_eq_top.mp (top_unique hle)

theorem positive_tilt_direction {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (S : Submodule ℝ (Vec d)) (x p : Vec d) (hx : x ∉ S) :
    ∃ g : Vec d →ₗ[ℝ] ℝ, g x ≠ 0 ∧ S ≤ LinearMap.ker g ∧
      ∃ q ∈ P.generators, 0 < g (q - p) := by
  obtain ⟨g, hgx, hS⟩ := Submodule.exists_le_ker_of_notMem hx
  have hg : g ≠ 0 := by
    intro hz
    exact hgx (by rw [hz]; rfl)
  obtain ⟨q, hq, hqne⟩ := nonzero_not_constant_on_generators P hP g hg (g p)
  rcases lt_or_gt_of_ne hqne with hlt | hgt
  · refine ⟨-g, ?_, ?_, q, hq, ?_⟩
    · simpa only [LinearMap.neg_apply, neg_ne_zero] using hgx
    · intro y hy
      change -g y = 0
      rw [show g y = 0 from hS hy, neg_zero]
    · change 0 < -g (q - p)
      rw [map_sub]
      linarith
  · exact ⟨g, hgx, hS, q, hq, by rw [map_sub]; exact sub_pos.mpr hgt⟩

theorem nonzero_functional_kernel_rank {d : ℕ} (f : Vec d →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    0 < d ∧ Module.finrank ℝ (LinearMap.ker f) = d - 1 := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hf), finrank_top,
    Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- A face of codimension at least two can be enlarged while remaining a
proper exposed face. The finite tilt reaches an additional generator. -/
theorem enlarge_face_of_dim_lt {d k : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (F : Set (Vec d)) (hF : P.IsFaceDim k F) (hk : k < d - 1) :
    ∃ G : Set (Vec d), G.Nonempty ∧ IsExposed ℝ P.carrier G ∧
      G ≠ P.carrier ∧ F ⊂ G := by
  classical
  obtain ⟨f, hf, c, hbound, heq⟩ := proper_face_support_nonzero P hP F hF
    (lt_of_lt_of_le hk (Nat.sub_le d 1))
  have hvalues : ∀ y ∈ F, f y = c := fun y hy => (heq ▸ hy).2
  have hle := support_vectorSpan_le_ker F hF.1 f c hvalues
  have hker := (nonzero_functional_kernel_rank f hf).2
  have hstrict : vectorSpan ℝ F < LinearMap.ker f := by
    apply lt_of_le_of_ne hle
    intro he
    have hd := congrArg (fun S : Submodule ℝ (Vec d) => Module.finrank ℝ S) he
    dsimp only at hd
    rw [hF.2.2, hker] at hd
    omega
  obtain ⟨x, hxf, hxF⟩ := SetLike.exists_of_lt hstrict
  obtain ⟨p, hp⟩ := hF.1
  obtain ⟨g, hgx, hgker, q, hq, hgq⟩ :=
    positive_tilt_direction P hP (vectorSpan ℝ F) x p hxF
  let a : {z : Vec d // z ∈ P.generators} → ℝ := fun i => c - f i.val
  let b : {z : Vec d // z ∈ P.generators} → ℝ := fun i => g (i.val - p)
  have ha : ∀ i, 0 ≤ a i := fun i =>
    sub_nonneg.mpr (hbound i.val (subset_convexHull ℝ _ i.property))
  have hbzero : ∀ i, a i = 0 → b i = 0 := by
    intro i hi
    have hfi : f i.val = c := (sub_eq_zero.mp hi).symm
    have hiF : i.val ∈ F := by
      rw [heq]
      exact ⟨subset_convexHull ℝ _ i.property, hfi⟩
    exact hgker (vsub_mem_vectorSpan ℝ hiF hp)
  obtain ⟨t, ht, hsafe, j, hbj, htight⟩ :=
    finite_support_tilt a b ha hbzero ⟨⟨q, hq⟩, hgq⟩
  let l := f + t • g
  let offset := c + t * g p
  let G := P.carrier ∩ {y | l y = offset}
  have hgen : ∀ y ∈ P.generators, l y ≤ offset := by
    intro y hy
    have hh := hsafe ⟨y, hy⟩
    dsimp [a, b] at hh
    rw [map_sub] at hh
    change f y + t * g y ≤ c + t * g p
    nlinarith
  have hFG : F ⊆ G := by
    intro y hy
    have hgy : g y = g p := by
      have hh := hgker (vsub_mem_vectorSpan ℝ hy hp)
      change g (y - p) = 0 at hh
      rw [map_sub] at hh
      exact sub_eq_zero.mp hh
    refine ⟨hF.2.1.subset hy, ?_⟩
    change f y + t * g y = c + t * g p
    rw [hvalues y hy, hgy]
  have hG : IsExposed ℝ P.carrier G :=
    support_isExposed (P.generators : Set (Vec d)) l.toContinuousLinearMap offset hgen
  have hl : l ≠ 0 := by
    intro hz
    have hh := congrArg (fun m : Vec d →ₗ[ℝ] ℝ => m x) hz
    change f x + t * g x = 0 at hh
    change f x = 0 at hxf
    rw [hxf, zero_add] at hh
    exact (mul_ne_zero (ne_of_gt ht) hgx) hh
  have hproper : G ≠ P.carrier := by
    obtain ⟨r, hr, hrne⟩ := nonzero_not_constant_on_generators P hP l hl offset
    intro hGP
    have hrG : r ∈ G := by
      rw [hGP]
      exact subset_convexHull ℝ _ hr
    exact hrne hrG.2
  have hjG : j.val ∈ G := by
    refine ⟨subset_convexHull ℝ _ j.property, ?_⟩
    dsimp [a, b] at htight
    rw [map_sub] at htight
    change f j.val + t * g j.val = c + t * g p
    nlinarith
  have hjF : j.val ∉ F := by
    intro hj
    have hb : b j = 0 := hgker (vsub_mem_vectorSpan ℝ hj hp)
    exact (ne_of_gt hbj) hb
  exact ⟨G, ⟨p, hFG hp⟩, hG, hproper, hFG, fun hGF => hjF (hGF hjG)⟩

theorem proper_exposed_support_nonzero {d : ℕ} (P : Polytope d)
    (F : Set (Vec d)) (hne : F.Nonempty) (hF : IsExposed ℝ P.carrier F)
    (hproper : F ≠ P.carrier) :
    ∃ f : Vec d →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∃ c : ℝ,
      (∀ x ∈ P.carrier, f x ≤ c) ∧ F = P.carrier ∩ {x | f x = c} := by
  obtain ⟨f, c, hbound, heq⟩ := nonempty_exposed_support P F hne hF
  refine ⟨f, ?_, c, hbound, heq⟩
  intro hz
  obtain ⟨p, hp⟩ := hne
  have hc : c = 0 := by
    have hpc := (heq ▸ hp).2
    simpa only [hz, LinearMap.zero_apply] using hpc.symm
  apply hproper
  rw [heq]
  ext x
  simp [hz, hc]

/-- Maximal nonempty proper exposed faces have the required codimension one. -/
theorem maximal_proper_exposed_isFacet {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (F : Set (Vec d)) (hne : F.Nonempty) (hF : IsExposed ℝ P.carrier F)
    (hproper : F ≠ P.carrier)
    (hmax : ∀ G : Set (Vec d), G.Nonempty → IsExposed ℝ P.carrier G →
      G ≠ P.carrier → F ⊆ G → G = F) : P.IsFacet F := by
  obtain ⟨f, hf, c, _, heq⟩ := proper_exposed_support_nonzero P F hne hF hproper
  have hker := nonzero_functional_kernel_rank f hf
  have hle := support_vectorSpan_le_ker F hne f c (fun x hx => (heq ▸ hx).2)
  have hrank := Submodule.finrank_mono hle
  rw [hker.2] at hrank
  have hrankEq : Module.finrank ℝ (vectorSpan ℝ F) = d - 1 := by
    apply le_antisymm hrank
    by_contra hn
    have hlt := lt_of_not_ge hn
    obtain ⟨G, hGne, hG, hGproper, hFG⟩ :=
      enlarge_face_of_dim_lt P hP F ⟨hne, hF, rfl⟩ hlt
    have he := hmax G hGne hG hGproper hFG.1
    exact hFG.2 (by rw [he])
  exact ⟨hker.1, hne, hF, hrankEq⟩

/-- Every nonempty proper exposed face of a full-dimensional real finite hull
is contained in an actual geometric facet. -/
theorem exists_facet_containing_proper_exposed {d : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) (F : Set (Vec d)) (hne : F.Nonempty)
    (hF : IsExposed ℝ P.carrier F) (hproper : F ≠ P.carrier) :
    ∃ G : P.Facet, F ⊆ G.val := by
  obtain ⟨G, hGne, hG, hGproper, hFG, hmax⟩ :=
    exists_maximal_proper_exposed_face P F hne hF hproper
  exact ⟨⟨G, maximal_proper_exposed_isFacet P hP G hGne hG hGproper hmax⟩, hFG⟩

end Hirsch13.Geometry
