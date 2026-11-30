import Hirsch13.Lift.SuspensionFacets

namespace Hirsch13.Lift

/-- A support functional independent of height supports the suspension too. -/
theorem projected_support_exposed {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (f : Vec d →ₗ[ℝ] ℝ) (c : ℝ) (hbound : ∀ x ∈ P.carrier, f x ≤ c) :
    IsExposed ℝ (suspension P v).carrier
      ((suspension P v).carrier ∩ {y | f (project y) = c}) := by
  apply Geometry.support_isExposed ((suspension P v).generators : Set (Vec (d + 1)))
    (f.comp project).toContinuousLinearMap c
  intro y hy
  exact hbound _ (project_mem_original P v (subset_convexHull ℝ _ hy))

theorem projected_support_missing {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : P.Facet) (f : Vec d →ₗ[ℝ] ℝ) (c : ℝ)
    (hbound : ∀ x ∈ P.carrier, f x ≤ c) (heq : F.val = P.carrier ∩ {x | f x = c})
    (hv : f v.val < c) :
    (suspension P v).carrier ∩ {y | f (project y) = c} = embed '' F.val := by
  let R := (suspension P v).carrier ∩ {y | f (project y) = c}
  have hR := projected_support_exposed P v f c hbound
  have hb : embed '' F.val ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [heq] at hx
    exact ⟨embed_mem_suspension P v hx.1, by simpa using hx.2⟩
  have hne : R.Nonempty := (F.property.2.1.image embed).mono hb
  apply Set.Subset.antisymm
  · change R ⊆ _
    rw [Geometry.exposed_eq_convexHull_generators (suspension P v) R hne hR]
    apply convexHull_min _ ((F.property.2.2.1.convex (convex_convexHull ℝ _)).linear_image embed)
    rintro z ⟨hzgen, hzR⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · have he : f v.val = c := by simpa using hzR.2
      linarith
    · have he : f v.val = c := by simpa using hzR.2
      linarith
    · refine ⟨x, ?_, rfl⟩
      rw [heq]
      exact ⟨subset_convexHull ℝ _ hx, by simpa using hzR.2⟩
  · exact hb

theorem projected_support_containing {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) (f : Vec d →ₗ[ℝ] ℝ) (c : ℝ)
    (hbound : ∀ x ∈ P.carrier, f x ≤ c) (heq : F.val = P.carrier ∩ {x | f x = c})
    (hv : v.val ∈ F.val) :
    (suspension P v).carrier ∩ {y | f (project y) = c} =
      (facetOver P hP v F 1 (Or.inl rfl)).val := by
  rw [facetOver_shape_containing P hP v F 1 (Or.inl rfl) hv]
  let R := (suspension P v).carrier ∩ {y | f (project y) = c}
  have hR := projected_support_exposed P v f c hbound
  have hvc : f v.val = c := (heq ▸ hv).2
  have hu : point v.val 1 ∈ R := ⟨upper_mem_suspension P v, by simpa using hvc⟩
  have hl : point v.val (-1) ∈ R := ⟨lower_mem_suspension P v, by simpa using hvc⟩
  have hb : embed '' F.val ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [heq] at hx
    exact ⟨embed_mem_suspension P v hx.1, by simpa using hx.2⟩
  apply Set.Subset.antisymm
  · change R ⊆ _
    rw [Geometry.exposed_eq_convexHull_generators (suspension P v) R ⟨_, hu⟩ hR]
    apply convexHull_mono
    rintro z ⟨hzgen, hzR⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · apply Set.mem_insert_of_mem
      apply Set.mem_insert_of_mem
      refine ⟨x, ?_, rfl⟩
      rw [heq]
      exact ⟨subset_convexHull ℝ _ hx, by simpa using hzR.2⟩
  · exact convexHull_min (Set.insert_subset hu (Set.insert_subset hl hb))
      (hR.convex (convex_convexHull ℝ _))

end Hirsch13.Lift
