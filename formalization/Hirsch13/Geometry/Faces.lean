import Hirsch13.Geometry.SupportingFaces

namespace Hirsch13.Geometry

/-- An equality-set form of the exposing functional, including the whole
polytope when the functional is zero. -/
theorem nonempty_exposed_support {d : ℕ} (P : Polytope d)
    (F : Set (Vec d)) (hne : F.Nonempty) (hF : IsExposed ℝ P.carrier F) :
    ∃ f : Vec d →ₗ[ℝ] ℝ, ∃ c : ℝ,
      (∀ x ∈ P.carrier, f x ≤ c) ∧ F = P.carrier ∩ {x | f x = c} := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨f, hf⟩ := hF ⟨p, hp⟩
  have hpm := hp
  rw [hf] at hpm
  have hbound : ∀ x ∈ P.carrier, f x ≤ f p := hpm.2
  have heq : F = P.carrier ∩ {x | f x = f p} := by
    rw [hf]
    ext x
    constructor
    · rintro ⟨hx, hm⟩
      exact ⟨hx, le_antisymm (hbound x hx) (hm p hpm.1)⟩
    · rintro ⟨hx, he⟩
      refine ⟨hx, ?_⟩
      intro y hy
      rw [he]
      exact hbound y hy
  exact ⟨f.toLinearMap, f p, hbound, heq⟩

/-- A lower-dimensional nonempty exposed face of a full-dimensional polytope
has a nonzero real supporting functional, in every ambient dimension. -/
theorem proper_face_support_nonzero {d k : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) (F : Set (Vec d)) (hF : P.IsFaceDim k F) (hk : k < d) :
    ∃ f : Vec d →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∃ c : ℝ,
      (∀ x ∈ P.carrier, f x ≤ c) ∧ F = P.carrier ∩ {x | f x = c} := by
  obtain ⟨f, c, hbound, heq⟩ := nonempty_exposed_support P F hF.1 hF.2.1
  refine ⟨f, ?_, c, hbound, heq⟩
  intro hz
  obtain ⟨p, hp⟩ := hF.1
  have hc : c = 0 := by
    have hpc := (heq ▸ hp).2
    simpa only [hz, LinearMap.zero_apply] using hpc.symm
  have hwhole : F = P.carrier := by
    rw [heq]
    ext x
    simp [hz, hc]
  have hd := hF.2.2
  rw [hwhole, ← direction_affineSpan, hP,
    AffineSubspace.direction_top ℝ (Vec d) (Vec d)] at hd
  have hdk : d = k := by
    simpa only [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hd
  exact (Nat.ne_of_lt hk) hdk.symm

theorem facet_support_nonzero {d : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) (F : P.Facet) :
    ∃ f : Vec d →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∃ c : ℝ,
      (∀ x ∈ P.carrier, f x ≤ c) ∧ F.val = P.carrier ∩ {x | f x = c} :=
  proper_face_support_nonzero P hP F.val F.property.2 (Nat.sub_lt F.property.1 (by decide))

theorem support_vectorSpan_le_ker {d : ℕ} (F : Set (Vec d)) (hne : F.Nonempty)
    (f : Vec d →ₗ[ℝ] ℝ) (c : ℝ) (hc : ∀ x ∈ F, f x = c) :
    vectorSpan ℝ F ≤ LinearMap.ker f := by
  obtain ⟨p, hp⟩ := hne
  rw [vectorSpan_eq_span_vsub_set_right ℝ hp]
  apply Submodule.span_le.mpr
  rintro x ⟨y, hy, rfl⟩
  change f (y - p) = 0
  rw [map_sub, hc y hy, hc p hp, sub_self]

/-- Nested nonempty exposed faces of equal affine dimension are equal. -/
theorem face_eq_of_subset_of_same_dim {d k : ℕ} (P : Polytope d)
    (F G : Set (Vec d)) (hF : P.IsFaceDim k F) (hG : P.IsFaceDim k G)
    (hFG : F ⊆ G) : F = G := by
  obtain ⟨f, c, _, heq⟩ := nonempty_exposed_support P F hF.1 hF.2.1
  have hc : ∀ x ∈ F, f x = c := fun x hx => (heq ▸ hx).2
  have hspan : vectorSpan ℝ F = vectorSpan ℝ G :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hFG)
      (hF.2.2.trans hG.2.2.symm)
  obtain ⟨p, hp⟩ := hF.1
  apply Set.Subset.antisymm hFG
  intro x hx
  rw [heq]
  refine ⟨hG.2.1.subset hx, ?_⟩
  have hv : x - p ∈ vectorSpan ℝ F := by
    rw [hspan]
    exact vsub_mem_vectorSpan ℝ hx (hFG hp)
  have hk := support_vectorSpan_le_ker F hF.1 f c hc hv
  change f (x - p) = 0 at hk
  rw [map_sub, hc p hp] at hk
  exact sub_eq_zero.mp hk

theorem facet_eq_of_subset {d : ℕ} (P : Polytope d) (F G : P.Facet)
    (hFG : F.val ⊆ G.val) : F = G :=
  Subtype.ext (face_eq_of_subset_of_same_dim P F.val G.val F.property.2 G.property.2 hFG)

theorem distinct_facets_not_subset {d : ℕ} (P : Polytope d) (F G : P.Facet)
    (hne : F ≠ G) : ¬F.val ⊆ G.val := fun h => hne (facet_eq_of_subset P F G h)

theorem exposed_face_determined_by_generators {d : ℕ} (P : Polytope d)
    (F : Set (Vec d)) (hF : IsExposed ℝ P.carrier F) :
    F = convexHull ℝ ((P.generators : Set (Vec d)) ∩ F) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact exposed_eq_convexHull_generators P F hne hF

/-- All real exposed faces, including the empty face, form a finite family.
Only their traces on the finite generating set are used in this proof. -/
theorem finite_exposed_faces {d : ℕ} (P : Polytope d) :
    {F : Set (Vec d) | IsExposed ℝ P.carrier F}.Finite := by
  classical
  let trace : {F : Set (Vec d) // IsExposed ℝ P.carrier F} →
      Set (P.generators : Set (Vec d)) := fun F => {x | x.val ∈ F.val}
  have hinj : Function.Injective trace := by
    intro F G h
    apply Subtype.ext
    have ht : (P.generators : Set (Vec d)) ∩ F.val =
        (P.generators : Set (Vec d)) ∩ G.val := by
      ext x
      constructor
      · intro hx
        refine ⟨hx.1, ?_⟩
        have hm : (⟨x, hx.1⟩ : (P.generators : Set (Vec d))) ∈ trace F := hx.2
        rw [h] at hm
        exact hm
      · intro hx
        refine ⟨hx.1, ?_⟩
        have hm : (⟨x, hx.1⟩ : (P.generators : Set (Vec d))) ∈ trace G := hx.2
        rw [← h] at hm
        exact hm
    rw [exposed_face_determined_by_generators P F.val F.property,
      exposed_face_determined_by_generators P G.val G.property, ht]
  exact @Set.toFinite _ {F : Set (Vec d) | IsExposed ℝ P.carrier F}
    (Finite.of_injective trace hinj)

/-- A nonempty proper exposed face lies in a maximal proper exposed face.
Identifying this maximal face as a facet still requires a dimension argument. -/
theorem exists_maximal_proper_exposed_face {d : ℕ} (P : Polytope d)
    (F : Set (Vec d)) (hne : F.Nonempty) (hF : IsExposed ℝ P.carrier F)
    (hproper : F ≠ P.carrier) :
    ∃ G : Set (Vec d), G.Nonempty ∧ IsExposed ℝ P.carrier G ∧ G ≠ P.carrier ∧
      F ⊆ G ∧ ∀ H : Set (Vec d), H.Nonempty → IsExposed ℝ P.carrier H →
        H ≠ P.carrier → G ⊆ H → H = G := by
  let S := {G : Set (Vec d) | G.Nonempty ∧ IsExposed ℝ P.carrier G ∧ G ≠ P.carrier}
  have hfinite : S.Finite := (finite_exposed_faces P).subset (fun _ h => h.2.1)
  obtain ⟨G, hFG, hmax⟩ := hfinite.exists_le_maximal (show F ∈ S from ⟨hne, hF, hproper⟩)
  refine ⟨G, hmax.1.1, hmax.1.2.1, hmax.1.2.2, hFG, ?_⟩
  intro H hHne hH hHproper hGH
  exact Set.Subset.antisymm (hmax.2 ⟨hHne, hH, hHproper⟩ hGH) hGH

end Hirsch13.Geometry
