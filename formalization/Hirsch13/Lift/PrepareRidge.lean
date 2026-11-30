import Hirsch13.Lift.ResolveGeneric

namespace Hirsch13.Lift.RidgePrismatoid

/-- Perform a genuine small generic inward push, simultaneously preserving
counts, the marked ridge/facet geometry, removability and the facet map. -/
theorem prepare {d : ℕ} (R : RidgePrismatoid d) (v : R.polytope.Vertex)
    (hv : v.val ∈ R.lower)
    (hrem : affineSpan ℝ ((R.polytope.carrier.extremePoints ℝ ∩ R.lower) \ {v.val}) =
      affineSpan ℝ R.lower) :
    ∃ S : RidgePrismatoid d, Nat.card S.polytope.Vertex = Nat.card R.polytope.Vertex ∧
      ∃ w : S.polytope.Vertex, w.val ∈ S.lower ∧
        affineSpan ℝ ((S.polytope.carrier.extremePoints ℝ ∩ S.lower) \ {w.val}) = affineSpan ℝ S.lower ∧
        GenericFaceVertex S.polytope w S.lower ∧
        ∃ label : S.polytope.Facet → R.polytope.Facet,
          Graph.EdgeCollapsing S.polytope.facetGraph R.polytope.facetGraph label ∧
          label S.upper = R.upper ∧
          ∀ H, S.lower ⊆ H.val → R.lower ⊆ (label H).val := by
  obtain ⟨q, hq, εg, hg, hgeneric⟩ := exists_generic_push_in_face R.polytope v R.lower R.lower_ridge.2 hv
  have hqP : q ∈ R.polytope.carrier := R.lower_ridge.2.2.1.subset hq
  obtain ⟨εs, hs, hs1, hsmall⟩ := exists_small_push R.polytope R.fullDimensional v q hqP
  obtain ⟨εm, hm, hmaps⟩ := exists_small_push_facet_map R.polytope R.fullDimensional v q hqP
  obtain ⟨εv, hvε, hverts⟩ := push_vertex_map_stable R.polytope v q
  let ε := min εg (min εs (min εm εv))
  let t := ε / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have ht0 : 0 < t := by dsimp [t]; positivity
  have htε : t < ε := by dsimp [t]; linarith
  have htg : t < εg := htε.trans_le (min_le_left _ _)
  have hts : t < εs := htε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htm : |t| < εm := by
    rw [abs_of_pos ht0]
    exact htε.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htv : |t| < εv := by
    rw [abs_of_pos ht0]
    exact htε.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht1 : t < 1 := hts.trans_le hs1
  have hsmallt := hsmall t ht0.le hts
  have hvertex := hverts t htv
  let S := R.pushed v hv q hq t ht0.le ht1 hsmallt.1 hrem
  have hw : pushPoint v.val q t ∈ S.polytope.carrier.extremePoints ℝ := by
    simpa only [pushMap_chosen] using hvertex.2 v.val v.property
  let w : S.polytope.Vertex := ⟨pushPoint v.val q t, hw⟩
  have hgq : (Geometry.dotLinear R.normal) q = (Geometry.dotLinear R.normal) v.val :=
    ((R.lower_eq ▸ hq).2).trans ((R.lower_eq ▸ hv).2).symm
  have hwS : w.val ∈ S.lower := by
    refine ⟨hw.1, ?_⟩
    have hh := pushMap_preserves_functional v.val q t (Geometry.dotLinear R.normal) hgq v.val
    rw [pushMap_chosen] at hh
    exact hh.trans ((R.lower_eq ▸ hv).2)
  have hSsub : S.lower ⊆ R.lower := by
    rintro x ⟨hx, hxl⟩
    rw [R.lower_eq]
    exact ⟨hsmallt.2.2.1 hx, hxl⟩
  have hremold := removable_span_after_push R.polytope v R.lower q t
    (Geometry.dotLinear R.normal) R.lo R.lower_eq hrem hvertex.1 hvertex.2 hSsub
  have hspanS : affineSpan ℝ S.lower = affineSpan ℝ R.lower := by
    apply le_antisymm (affineSpan_mono ℝ hSsub)
    rw [← hremold]
    exact affineSpan_mono ℝ (fun x hx => hx.1.2)
  have hremS : affineSpan ℝ ((S.polytope.carrier.extremePoints ℝ ∩ S.lower) \ {w.val}) =
      affineSpan ℝ S.lower := hremold.trans hspanS.symm
  have hgenS : GenericFaceVertex S.polytope w S.lower :=
    genericFaceVertex_after_push R.polytope v R.lower S.lower (affineSpan_mono ℝ hSsub)
      q t hw (hgeneric t ht0 htg)
  obtain ⟨label, hlabel, hc, hdist⟩ := hmaps t htm
  have hupperLabel : label S.upper = R.upper := by
    apply Eq.symm
    apply Geometry.facet_eq_of_subset R.polytope R.upper (label S.upper)
    exact transverse_base_label_contains_base R.polytope v R.upper.val R.upper.property.2
      q t (Geometry.dotLinear R.normal) R.hi R.upper_eq hgq S.upper S.upper_eq label hlabel
  refine ⟨S, hsmallt.2.1, w, hwS, hremS, hgenS, label, hc, hupperLabel, ?_⟩
  intro H hSH
  exact push_labels_respect_marked_face R.polytope v q t R.lower R.lower_ridge.2 hv hq
    (Geometry.dotLinear R.normal) R.lo R.lower_eq label hlabel H hSH

/-- Generic preparation and transverse resolution together give a realised
prismatoid, preserving every count and every required first-neighbour label. -/
theorem resolve_with_removable_vertex {d : ℕ} (R : RidgePrismatoid d) (v : R.polytope.Vertex)
    (hv : v.val ∈ R.lower)
    (hrem : affineSpan ℝ ((R.polytope.carrier.extremePoints ℝ ∩ R.lower) \ {v.val}) =
      affineSpan ℝ R.lower) :
    ∃ Q : Prismatoid d, Nat.card Q.polytope.Vertex = Nat.card R.polytope.Vertex ∧
      ∃ label : Q.polytope.Facet → R.polytope.Facet,
        Graph.EdgeCollapsing Q.polytope.facetGraph R.polytope.facetGraph label ∧
        label Q.upper = R.upper ∧ R.lower ⊆ (label Q.lower).val ∧
        ∀ H, Q.polytope.facetGraph.Adj Q.lower H → R.lower ⊆ (label H).val := by
  obtain ⟨S, hcountS, w, hw, hremS, hgenS, prep, hprep, hprepU, hprepB⟩ := R.prepare v hv hrem
  obtain ⟨Q, hcountQ, resolve, hresolve, hresolveU, hresolveB, hresolveFirst⟩ :=
    S.resolve_generic w hw hremS hgenS
  refine ⟨Q, hcountQ.trans hcountS, prep ∘ resolve, ?_, ?_, hprepB _ hresolveB, ?_⟩
  · intro H K hHK
    rcases hresolve hHK with he | ha
    · exact Or.inl (congrArg prep he)
    · exact hprep ha
  · change prep (resolve Q.upper) = R.upper
    rw [hresolveU, hprepU]
  · intro H hH
    exact hprepB _ (hresolveFirst H hH)

end Hirsch13.Lift.RidgePrismatoid
