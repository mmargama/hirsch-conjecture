import Hirsch13.Lift.PrepareRidge
import Hirsch13.Lift.SuspensionLiftBridge

namespace Hirsch13.Lift

/-- The realised one-step lift when the lower base is the larger one. -/
theorem prismatoid_lift_one_step_large_lower {d L : ℕ} (Q : Prismatoid d)
    (hd : 2 ≤ d)
    (hlarge : d < Nat.card ↥(Q.polytope.carrier.extremePoints ℝ ∩ Q.lower.val))
    (hwidth : Q.WidthAtLeast L) :
    ∃ N : Prismatoid (d + 1), Nat.card N.polytope.Vertex = Nat.card Q.polytope.Vertex + 1 ∧
      N.WidthAtLeast (L + 1) := by
  classical
  obtain ⟨v, hv⟩ := exists_vertex_in_face Q.polytope Q.upper.val Q.upper.property.2
  have hvnot := prismatoid_upper_not_lower Q hv
  obtain ⟨a, ha, l, h, hlh, hb, hlo, hup⟩ := prismatoid_suspension_parallel Q v hv
  let S := suspension Q.polytope v
  let U := facetOver Q.polytope Q.fullDimensional v Q.upper 1 (Or.inl rfl)
  let R : RidgePrismatoid (d + 1) := {
    polytope := S
    fullDimensional := suspension_fullDimensional Q.polytope v Q.fullDimensional
    lower := embed '' Q.lower.val
    lower_ridge := (prismatoid_suspension_opposite_base Q v hv).1
    upper := U
    normal := a
    normal_ne := ha
    lo := l
    hi := h
    level_lt := hlh
    bounds := hb
    lower_eq := hlo
    upper_eq := hup
    covers := prismatoid_suspension_covers Q v hv
  }
  have hlargeR : (d + 1 - 2) + 1 < Nat.card ↥(R.polytope.carrier.extremePoints ℝ ∩ R.lower) := by
    change (d + 1 - 2) + 1 <
      Nat.card ↥((suspension Q.polytope v).carrier.extremePoints ℝ ∩ (embed '' Q.lower.val))
    rw [suspension_missing_facet_vertex_count Q.polytope v Q.lower hvnot]
    omega
  obtain ⟨w, hw, hrem⟩ := exists_removable_face_vertex R.polytope R.lower R.lower_ridge.2 hlargeR
  obtain ⟨N, hcount, label, hcollapse, hupper, hbase, hfirst⟩ := R.resolve_with_removable_vertex w hw hrem
  let back := oldFacet Q.polytope Q.fullDimensional v (by omega : 0 < d)
  let f : N.polytope.Facet → Q.polytope.Facet := back ∘ label
  have hc : Graph.EdgeCollapsing N.polytope.facetGraph Q.polytope.facetGraph f := by
    intro H K hHK
    rcases hcollapse hHK with he | hAdj
    · exact Or.inl (congrArg back he)
    · exact oldFacet_edgeCollapsing Q.polytope Q.fullDimensional v hd hAdj
  have hbase' : f N.lower = Q.lower :=
    oldFacet_eq_of_contains_embedded_facet Q.polytope Q.fullDimensional v (by omega)
      Q.lower (label N.lower) hbase
  have hupper' : f N.upper = Q.upper := by
    change back (label N.upper) = Q.upper
    rw [hupper]
    exact oldFacet_facetOver Q.polytope Q.fullDimensional v Q.upper 1 (Or.inl rfl) (by omega)
  have hfirst' : ∀ H, N.polytope.facetGraph.Adj N.lower H → f H = Q.lower := by
    intro H hH
    exact oldFacet_eq_of_contains_embedded_facet Q.polytope Q.fullDimensional v (by omega)
      Q.lower (label H) (hfirst H hH)
  refine ⟨N, hcount.trans (suspension_vertex_count Q.polytope v), ?_⟩
  exact Geometry.prismatoid_width_gain Q N (by omega) L f hc hbase' hupper' hfirst' hwidth

/-- A full geometric one-step lift. The only input conditions are dimension,
vertex excess and a genuine marked-base width bound. All selections, pushes,
transverse moves, facet maps and reachability are proved above. -/
theorem prismatoid_lift_one_step {d L : ℕ} (Q : Prismatoid d)
    (hd : 2 ≤ d) (hcard : 2 * d < Nat.card Q.polytope.Vertex) (hwidth : Q.WidthAtLeast L) :
    ∃ N : Prismatoid (d + 1), Nat.card N.polytope.Vertex = Nat.card Q.polytope.Vertex + 1 ∧
      N.WidthAtLeast (L + 1) := by
  obtain ⟨R, hP, hRwidth, hlarge⟩ := Q.exists_orientation_with_large_lower hcard hwidth
  obtain ⟨N, hcount, hNwidth⟩ := prismatoid_lift_one_step_large_lower R hd hlarge hRwidth
  rw [hP] at hcount
  exact ⟨N, hcount, hNwidth⟩

end Hirsch13.Lift
