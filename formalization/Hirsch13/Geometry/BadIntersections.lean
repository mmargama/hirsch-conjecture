import Hirsch13.Geometry.Faces

namespace Hirsch13.Geometry

/-- A nonempty intersection of distinct nonadjacent facets has codimension
at least three. Empty intersections are handled separately by the cone lemma. -/
theorem nonridge_intersection_codim_three {d : ℕ} (P : Polytope d) (hd : 2 ≤ d)
    (F G : P.Facet) (hne : F ≠ G) (hint : (F.val ∩ G.val).Nonempty)
    (hbad : ¬P.IsRidge (F.val ∩ G.val)) :
    Module.finrank ℝ (vectorSpan ℝ (F.val ∩ G.val)) + 3 ≤ d := by
  have hI := F.property.2.2.1.inter G.property.2.2.1
  have hupper := Submodule.finrank_mono
    (vectorSpan_mono ℝ (Set.inter_subset_left : F.val ∩ G.val ⊆ F.val))
  rw [F.property.2.2.2] at hupper
  have hneq : Module.finrank ℝ (vectorSpan ℝ (F.val ∩ G.val)) ≠ d - 1 := by
    intro he
    have hIF := face_eq_of_subset_of_same_dim P (F.val ∩ G.val) F.val
      ⟨hint, hI, he⟩ F.property.2 Set.inter_subset_left
    apply hne
    apply facet_eq_of_subset P F G
    intro y hy
    exact ((hIF.symm ▸ hy) : y ∈ F.val ∩ G.val).2
  have hneq2 : Module.finrank ℝ (vectorSpan ℝ (F.val ∩ G.val)) ≠ d - 2 := by
    intro he
    exact hbad ⟨hd, hint, hI, he⟩
  omega

theorem shifted_span_rank_le {d : ℕ} (H : Set (Vec d)) (hne : H.Nonempty)
    (c : Vec d) :
    Module.finrank ℝ (Submodule.span ℝ ((fun x => x - c) '' H)) ≤
      Module.finrank ℝ (vectorSpan ℝ H) + 1 := by
  obtain ⟨p, hp⟩ := hne
  let S := vectorSpan ℝ H ⊔ Submodule.span ℝ {p - c}
  have hle : Submodule.span ℝ ((fun x => x - c) '' H) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hxp : x - p ∈ S :=
      (show vectorSpan ℝ H ≤ S from le_sup_left) (vsub_mem_vectorSpan ℝ hx hp)
    have hpc : p - c ∈ S :=
      (show Submodule.span ℝ {p - c} ≤ S from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton _))
    convert S.add_mem hxp hpc using 1 <;> module
  have hspan := Submodule.finrank_mono hle
  have hsum := Submodule.finrank_add_le_finrank_add_finrank
    (vectorSpan ℝ H) (Submodule.span ℝ {p - c})
  have hline : Module.finrank ℝ (Submodule.span ℝ {p - c}) ≤ 1 := by
    simpa using (finrank_span_le_card ({p - c} : Set (Vec d)))
  exact hspan.trans (hsum.trans (Nat.add_le_add_left hline _))

theorem nonridge_cone_codim_two {d : ℕ} (P : Polytope d) (hd : 2 ≤ d)
    (F G : P.Facet) (hne : F ≠ G) (hbad : ¬P.IsRidge (F.val ∩ G.val)) (c : Vec d) :
    Module.finrank ℝ (Submodule.span ℝ ((fun x => x - c) '' (F.val ∩ G.val))) + 2 ≤ d := by
  rcases (F.val ∩ G.val).eq_empty_or_nonempty with he | hn
  · have hz : ((fun x : Vec d => x - c) '' (F.val ∩ G.val)) = ∅ := by
      rw [he, Set.image_empty]
    rw [hz, Submodule.span_empty, finrank_bot]
    exact hd
  · have hi := nonridge_intersection_codim_three P hd F G hne hn hbad
    have hs := shifted_span_rank_le (F.val ∩ G.val) hn c
    omega

/-- A facet cannot lie in a translate of a linear subspace of codimension
at least two. This supplies endpoint choices for the avoidance lemma. -/
theorem facet_has_point_outside_shifted_subspace {d : ℕ} (P : Polytope d) (F : P.Facet)
    (S : Submodule ℝ (Vec d)) (hS : Module.finrank ℝ S + 2 ≤ d) (c : Vec d) :
    ∃ x ∈ F.val, x - c ∉ S := by
  by_contra hn
  push_neg at hn
  obtain ⟨p, hp⟩ := F.property.2.1
  have hle : vectorSpan ℝ F.val ≤ S := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change x - p ∈ S
    have he : x - p = (x - c) - (p - c) := by module
    rw [he]
    exact S.sub_mem (hn x hx) (hn p hp)
  have hdim := Submodule.finrank_mono hle
  rw [F.property.2.2.2] at hdim
  have hh := (Nat.add_le_add_right hdim 2).trans hS
  have hd := F.property.1
  omega

end Hirsch13.Geometry
