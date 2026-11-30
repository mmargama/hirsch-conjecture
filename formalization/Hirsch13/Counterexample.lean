import Hirsch13.Lift.Iteration
import Hirsch13.Polar.Transport
import Mathlib.Combinatorics.SimpleGraph.Diam

namespace Hirsch13

/-- Two vertices of a bounded full-dimensional 13-polytope with precisely 26
geometric facets are joined by an edge walk, and every such walk has at least 14 edges. -/
def Hirsch13Counterexample : Prop :=
  ∃ P : Polytope 13, P.FullDimensional ∧ Bornology.IsBounded P.carrier ∧
    Nat.card P.Facet = 26 ∧ ∃ u v : P.Vertex, P.vertexGraph.Reachable u v ∧
      ∀ w : P.vertexGraph.Walk u v, 14 ≤ w.length

/-- Ordinary polarity carries the separation of the two lifted bases to the
edge graph of a single full-dimensional bounded real polytope. -/
theorem exists_hirsch13_counterexample_with_diameter :
    ∃ P : Polytope 13, P.FullDimensional ∧ Bornology.IsBounded P.carrier ∧
      Nat.card P.Facet = 26 ∧ P.vertexGraph.Connected ∧ 14 ≤ P.vertexGraph.diam ∧
      ∃ u v : P.Vertex, P.vertexGraph.Reachable u v ∧
        ∀ w : P.vertexGraph.Walk u v, 14 ≤ w.length := by
  obtain ⟨Q, hcard, hwidth⟩ := Lift.exists_prismatoid13_width14
  obtain ⟨P, hP, hb, hfacets, ⟨e⟩⟩ :=
    Polar.exists_polar_graph Q.polytope (by decide) Q.fullDimensional
  have hconn : P.vertexGraph.Connected := by
    apply (SimpleGraph.connected_iff _).mpr
    refine ⟨?_, ⟨e Q.lower⟩⟩
    intro u v
    have h := (Geometry.facet_reachable Q.polytope (by decide) Q.fullDimensional
      (e.symm u) (e.symm v)).map e.toHom
    change P.vertexGraph.Reachable (e (e.symm u)) (e (e.symm v)) at h
    simpa only [RelIso.apply_symm_apply] using h
  letI : Fintype P.Vertex := P.finite_extremePoints.fintype
  letI : Nonempty P.Vertex := ⟨e Q.lower⟩
  have hfinite := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hw := Polar.walk_lower_bound_transport _ _ e Q.lower Q.upper 14 hwidth.1 hwidth.2
  obtain ⟨w, he⟩ := hw.1.exists_walk_length_eq_dist
  have hdist : 14 ≤ P.vertexGraph.dist (e Q.lower) (e Q.upper) := he ▸ hw.2 w
  exact ⟨P, hP, hb, hfacets.trans hcard, hconn,
    hdist.trans (SimpleGraph.dist_le_diam hfinite), e Q.lower, e Q.upper, hw.1, hw.2⟩

theorem exists_hirsch13_counterexample : Hirsch13Counterexample := by
  obtain ⟨P, hP, hb, hf, _, _, hu⟩ := exists_hirsch13_counterexample_with_diameter
  exact ⟨P, hP, hb, hf, hu⟩

theorem exists_hirsch13_diameter_lower_bound :
    ∃ P : Polytope 13, P.FullDimensional ∧ Bornology.IsBounded P.carrier ∧
      Nat.card P.Facet = 26 ∧ P.vertexGraph.Connected ∧ 14 ≤ P.vertexGraph.diam := by
  obtain ⟨P, hP, hb, hf, hc, hd, _⟩ := exists_hirsch13_counterexample_with_diameter
  exact ⟨P, hP, hb, hf, hc, hd⟩

/-- The ordinary edge-graph diameter strictly exceeds the Hirsch allowance. -/
theorem exists_hirsch13_hirsch_violation :
    ∃ P : Polytope 13, P.FullDimensional ∧ Bornology.IsBounded P.carrier ∧
      Nat.card P.Facet = 26 ∧ P.vertexGraph.Connected ∧
        Nat.card P.Facet - 13 < P.vertexGraph.diam := by
  obtain ⟨P, hP, hb, hf, hc, hd⟩ := exists_hirsch13_diameter_lower_bound
  refine ⟨P, hP, hb, hf, hc, ?_⟩
  rw [hf]
  omega

end Hirsch13
