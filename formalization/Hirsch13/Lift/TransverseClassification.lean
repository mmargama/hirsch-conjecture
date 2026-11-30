import Hirsch13.Lift.TransverseRank

namespace Hirsch13.Lift

/-- Under the proved genericity condition, the new marked base is the only
facet that can gain rank over its old vertex trace. This is an all-facet
classification and does not assume simplicial lateral facets. -/
theorem nonbase_facet_trace_rank {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (B : Set (Vec d)) (hB : P.IsRidge B) (hgen : GenericFaceVertex P v B)
    (q : Vec d) (t : ℝ) (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ)
    (hBeq : B = P.carrier ∩ {x | g x = c}) (hvB : v.val ∈ B) (hgq : g q = c)
    (newBase : (push P v q t).Facet)
    (hnewBase : newBase.val = (push P v q t).carrier ∩ {x | g x = c})
    (H : (push P v q t).Facet) (hne : H ≠ newBase) :
    d - 1 ≤ Module.finrank ℝ (vectorSpan ℝ (oldTrace P v q t H.val)) := by
  let S := oldTrace P v q t H.val
  by_contra hn
  have hlt : Module.finrank ℝ (vectorSpan ℝ S) < d - 1 := lt_of_not_ge hn
  have hspan : affineSpan ℝ B ≤ affineSpan ℝ S := by
    rcases transverse_trace_rank_or_marked_span P v B hgen q t H.val H.property.2.1 H.property.2.2.1 with hr | hs
    · rw [H.property.2.2.2] at hr
      exact (not_lt_of_ge hr hlt).elim
    · exact hs
  have hlo := Submodule.finrank_mono (AffineSubspace.direction_le hspan)
  rw [direction_affineSpan, direction_affineSpan, hB.2.2.2] at hlo
  have hrank : Module.finrank ℝ (vectorSpan ℝ S) = d - 2 := by omega
  have heSpan : affineSpan ℝ B = affineSpan ℝ S := by
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ (hB.2.1.affineSpan ℝ) hspan
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hspan)
    rw [direction_affineSpan, direction_affineSpan]
    exact hB.2.2.2.trans hrank.symm
  have hSc : ∀ x ∈ S, g x = c := by
    intro x hx
    apply functional_constant_on_affineSpan g B c (fun y hy => (hBeq ▸ hy).2)
    rw [heSpan]
    exact mem_affineSpan ℝ hx
  apply hne
  apply Geometry.facet_eq_of_subset (push P v q t) H newBase
  rw [exposed_push_hull_trace P v q t H.val H.property.2.1 H.property.2.2.1]
  apply convexHull_min _ (newBase.property.2.2.1.convex (convex_convexHull ℝ _))
  rintro y ⟨x, hx, rfl⟩
  rw [hnewBase]
  refine ⟨H.property.2.2.1.subset hx.2, ?_⟩
  by_cases hxv : x = v.val
  · rw [hxv, pushMap_chosen]
    have hgv : g v.val = c := (hBeq ▸ hvB).2
    simp only [Set.mem_setOf_eq, pushPoint, map_add, map_smul, smul_eq_mul, hgv, hgq]
    ring
  · rw [pushMap_other _ _ _ _ hxv]
    exact hSc x hx

/-- Every facet other than the new base has a unique actual old-facet label,
provided the small-perturbation containment property has been established. -/
theorem nonbase_facet_unique_label {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (B : Set (Vec d)) (hB : P.IsRidge B) (hgen : GenericFaceVertex P v B)
    (q : Vec d) (t : ℝ) (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ)
    (hBeq : B = P.carrier ∩ {x | g x = c}) (hvB : v.val ∈ B) (hgq : g q = c)
    (newBase : (push P v q t).Facet)
    (hnewBase : newBase.val = (push P v q t).carrier ∩ {x | g x = c})
    (H : (push P v q t).Facet) (hne : H ≠ newBase)
    (hex : ∃ F : P.Facet, oldTrace P v q t H.val ⊆ F.val) :
    ∃! F : P.Facet, oldTrace P v q t H.val ⊆ F.val := by
  obtain ⟨F, hF⟩ := hex
  refine ⟨F, hF, ?_⟩
  intro G hG
  exact facets_eq_of_common_spanning_set P G F _
    (oldTrace_nonempty P v q t H.val H.property.2.1 H.property.2.2.1) hG hF
    (nonbase_facet_trace_rank P v B hB hgen q t g c hBeq hvB hgq newBase hnewBase H hne)

end Hirsch13.Lift
