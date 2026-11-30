import Hirsch13.Lift.RidgePrismatoid

namespace Hirsch13.Lift.RidgePrismatoid

/-- Resolving a prepared ridge gives a realised prismatoid and a complete
facet map, with every first neighbour labelled by a facet containing the
old ridge. The later suspension map turns those containments into equality. -/
theorem resolve_generic {d : ℕ} (R : RidgePrismatoid d) (v : R.polytope.Vertex)
    (hv : v.val ∈ R.lower)
    (hrem : affineSpan ℝ ((R.polytope.carrier.extremePoints ℝ ∩ R.lower) \ {v.val}) =
      affineSpan ℝ R.lower)
    (hgen : GenericFaceVertex R.polytope v R.lower) :
    ∃ Q : Prismatoid d, Nat.card Q.polytope.Vertex = Nat.card R.polytope.Vertex ∧
      ∃ label : Q.polytope.Facet → R.polytope.Facet,
        Graph.EdgeCollapsing Q.polytope.facetGraph R.polytope.facetGraph label ∧
        label Q.upper = R.upper ∧ R.lower ⊆ (label Q.lower).val ∧
        ∀ H, Q.polytope.facetGraph.Adj Q.lower H → R.lower ⊆ (label H).val := by
  let g := Geometry.dotLinear R.normal
  obtain ⟨q, hq, hqspan⟩ := exists_transverse_point_in_support R.polytope R.lower
    R.lower_ridge v.val hv g (Geometry.dotLinear_ne_zero R.normal_ne) R.lo
    (fun x hx => (R.lower_eq ▸ hx).2)
  obtain ⟨εd, hd, hdim⟩ := displacement_dimension_count_stable R.polytope R.fullDimensional v q
  obtain ⟨εm, hm, hmap⟩ := exists_small_transverse_facet_map R.polytope R.fullDimensional v
    R.lower R.lower_ridge hgen q
  let t := min εd εm / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htmin : t < min εd εm := by dsimp [t]; have := lt_min hd hm; linarith
  have htd : |t| < εd := by rw [abs_of_pos ht]; exact htmin.trans_le (min_le_left _ _)
  have htm : |t| < εm := by rw [abs_of_pos ht]; exact htmin.trans_le (min_le_right _ _)
  let Q := R.resolved v hv hrem q hq hqspan t ht.ne' (hdim t htd).1
  obtain ⟨label, hlabel, hc, hdist⟩ := hmap t htm
  have hgq : g q = g v.val := hq.trans ((R.lower_eq ▸ hv).2).symm
  have hU := displacement_preserves_disjoint_support_face R.polytope v R.upper.val
    R.upper.property.2 (R.lower_not_upper hv) g R.hi
    (fun x hx => (R.bounds x hx).2) R.upper_eq q hgq t
  have hUpper : Q.upper.val = (push R.polytope v q t).carrier ∩ {x | g x = R.hi} := hU.1.symm
  have hupperLabel : label Q.upper = R.upper := by
    apply Eq.symm
    apply Geometry.facet_eq_of_subset R.polytope R.upper (label Q.upper)
    exact transverse_base_label_contains_base R.polytope v R.upper.val R.upper.property.2
      q t g R.hi R.upper_eq hgq Q.upper hUpper label hlabel
  refine ⟨Q, (hdim t htd).2, label, hc, hupperLabel, ?_, ?_⟩
  · exact transverse_base_label_contains_base R.polytope v R.lower R.lower_ridge.2
      q t g R.lo R.lower_eq hgq Q.lower rfl label hlabel
  · intro H hH
    exact transverse_first_neighbour_label_contains_base R.polytope v R.lower R.lower_ridge hgen
      q t g R.lo R.lower_eq hgq Q.lower rfl label hlabel H hH

end Hirsch13.Lift.RidgePrismatoid
