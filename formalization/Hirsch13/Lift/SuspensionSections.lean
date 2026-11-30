import Hirsch13.Lift.SuspensionFacetClassification

namespace Hirsch13.Lift

/-- The old chosen vertex is the midpoint of the new apices. -/
theorem chosen_mem_openSegment {d : ℕ} (v : Vec d) :
    embed v ∈ openSegment ℝ (point v 1) (point v (-1)) := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num [point, embed]
  · simp [point, embed]
    ring

theorem exposed_apices_iff {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (R : Set (Vec (d + 1))) (hR : IsExposed ℝ (suspension P v).carrier R) :
    embed v.val ∈ R ↔ point v.val 1 ∈ R ∧ point v.val (-1) ∈ R := by
  constructor
  · intro hv
    exact ⟨hR.isExtreme.left_mem_of_mem_openSegment (upper_mem_suspension P v)
      (lower_mem_suspension P v) hv (chosen_mem_openSegment v.val),
      hR.isExtreme.right_mem_of_mem_openSegment (upper_mem_suspension P v)
      (lower_mem_suspension P v) hv (chosen_mem_openSegment v.val)⟩
  · rintro ⟨hu, hl⟩
    exact (hR.convex (convex_convexHull ℝ _)).openSegment_subset hu hl
      (chosen_mem_openSegment v.val)

/-- A positive-dimensional exposed face must contain an embedded old generator. -/
theorem exposed_has_old_generator {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (R : Set (Vec (d + 1))) (hRne : R.Nonempty)
    (hR : IsExposed ℝ (suspension P v).carrier R)
    (hrank : 0 < Module.finrank ℝ (vectorSpan ℝ R)) :
    ∃ x ∈ P.generators, embed x ∈ R := by
  by_contra hn
  push_neg at hn
  have hHull := Geometry.exposed_eq_convexHull_generators (suspension P v) R hRne hR
  have hnot : ∀ p, ¬R ⊆ {p} := by
    intro p hsub
    have hh := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
    rw [vectorSpan_singleton, finrank_bot] at hh
    omega
  by_cases hu : point v.val 1 ∈ R
  · have hl : point v.val (-1) ∉ R := by
      intro hl
      exact hn v.val (P.extremePoints_subset_generators v.property)
        ((exposed_apices_iff P v R hR).mpr ⟨hu, hl⟩)
    apply hnot (point v.val 1)
    rw [hHull]
    apply convexHull_min _ (convex_singleton _)
    rintro z ⟨hzgen, hzR⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Set.mem_singleton _
    · exact (hl hzR).elim
    · exact (hn x hx hzR).elim
  · apply hnot (point v.val (-1))
    rw [hHull]
    apply convexHull_min _ (convex_singleton _)
    rintro z ⟨hzgen, hzR⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · exact (hu hzR).elim
    · exact Set.mem_singleton _
    · exact (hn x hx hzR).elim

/-- Any exposed face with nonempty height-zero section has affine dimension
at most one more than its section. No simpliciality assumption is used. -/
theorem exposed_rank_le_section_add_one {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (R : Set (Vec (d + 1))) (hRne : R.Nonempty)
    (hR : IsExposed ℝ (suspension P v).carrier R)
    (I : Set (Vec d)) (hI : I.Nonempty)
    (hsection : ∀ x, embed x ∈ R ↔ x ∈ I) :
    Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ I) + 1 := by
  have hHull := Geometry.exposed_eq_convexHull_generators (suspension P v) R hRne hR
  by_cases ha : point v.val 1 ∈ R ∨ point v.val (-1) ∈ R
  · obtain ⟨s, hs, hapex⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ point v.val s ∈ R := by
      rcases ha with hu | hl
      · exact ⟨1, Or.inl rfl, hu⟩
      · exact ⟨-1, Or.inr rfl, hl⟩
    let A := affineSpan ℝ (insert (point v.val s) (embed '' I))
    have hpA : point v.val s ∈ A := mem_affineSpan ℝ (Set.mem_insert _ _)
    have hsubA : R ⊆ (A : Set (Vec (d + 1))) := by
      rw [hHull]
      apply convexHull_min _ A.convex
      rintro z ⟨hzgen, hzR⟩
      rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
      · rcases hs with hs | hs
        · simpa [hs] using hpA
        · have hvI := (hsection v.val).mp ((exposed_apices_iff P v R hR).mpr
            ⟨hzR, by simpa [hs] using hapex⟩)
          simpa [A, hs] using opposite_apex_mem_span I v.val hvI s
      · rcases hs with hs | hs
        · have hvI := (hsection v.val).mp ((exposed_apices_iff P v R hR).mpr
            ⟨by simpa [hs] using hapex, hzR⟩)
          simpa [A, hs] using opposite_apex_mem_span I v.val hvI s
        · simpa [hs] using hpA
      · exact mem_affineSpan ℝ (Set.mem_insert_of_mem _ ⟨x, (hsection x).mp hzR, rfl⟩)
    have hAdim : Module.finrank ℝ (vectorSpan ℝ (A : Set (Vec (d + 1)))) =
        Module.finrank ℝ (vectorSpan ℝ I) + 1 := by
      rw [← AffineSubspace.direction_eq_vectorSpan]
      dsimp only [A]
      rw [direction_affineSpan]
      exact pyramid_vectorSpan_rank I hI _ (by rcases hs with rfl | rfl <;> norm_num)
    exact hAdim ▸ Submodule.finrank_mono (vectorSpan_mono ℝ hsubA)
  · push_neg at ha
    have hsub : R ⊆ convexHull ℝ (embed '' I) := by
      rw [hHull]
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro z ⟨hzgen, hzR⟩
      rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
      · exact (ha.1 hzR).elim
      · exact (ha.2 hzR).elim
      · exact subset_convexHull ℝ _ ⟨x, (hsection x).mp hzR, rfl⟩
    have hr := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
    rw [vectorSpan_convexHull_eq, embed_vectorSpan_rank] at hr
    exact hr.trans (Nat.le_succ _)

end Hirsch13.Lift
