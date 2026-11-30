import Hirsch13.Polar.Graph
import Hirsch13.Polar.Counts
import Hirsch13.Geometry.TranslationGraph
noncomputable section

namespace Hirsch13.Polar

/-- Translate to an interior origin and take the proved ordinary polar.
The facet count and graph both refer to actual geometric objects. -/
theorem exists_polar_graph {d : ℕ} (P : Polytope d) (hd : 2 ≤ d)
    (hP : P.FullDimensional) :
    ∃ R : Polytope d, R.FullDimensional ∧ Bornology.IsBounded R.carrier ∧
      Nat.card R.Facet = Nat.card P.Vertex ∧ Nonempty (P.facetGraph ≃g R.vertexGraph) := by
  obtain ⟨Q,h0,hQ,hcard,⟨e⟩⟩ := Geometry.exists_centred_polytope P hP
  refine ⟨ordinaryPolarPolytope Q h0, ordinaryPolarPolytope_fullDimensional Q h0,
    (ordinaryPolarPolytope Q h0).carrier_isBounded, ?_,
    ⟨e.trans (facetPolarVertexGraphIso Q hd h0)⟩⟩
  rw [polar_facet_count Q (by omega) h0, hcard]

/-- An exact graph isomorphism transports reachability and every walk's
length, including a uniform lower bound. -/
theorem walk_lower_bound_transport {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G ≃g H) (u v : V) (L : ℕ)
    (hr : G.Reachable u v) (hL : ∀ w : G.Walk u v, L ≤ w.length) :
    H.Reachable (e u) (e v) ∧ ∀ w : H.Walk (e u) (e v), L ≤ w.length := by
  refine ⟨hr.map e.toHom, ?_⟩
  intro w
  let w' := (w.map e.symm.toHom).copy (e.left_inv u) (e.left_inv v)
  have hh := hL w'
  simpa [w'] using hh

/-- The full ordinary-polar consequence used by the final assembly. -/
theorem prismatoid_polar_consequence {d L : ℕ} (Q : Prismatoid d)
    (hd : 2 ≤ d) (hwidth : Q.WidthAtLeast L) :
    ∃ R : Polytope d, R.FullDimensional ∧ Bornology.IsBounded R.carrier ∧
      Nat.card R.Facet = Nat.card Q.polytope.Vertex ∧
      ∃ u v : R.Vertex, R.vertexGraph.Reachable u v ∧
        ∀ w : R.vertexGraph.Walk u v, L ≤ w.length := by
  obtain ⟨R,hR,hb,hcard,⟨e⟩⟩ := exists_polar_graph Q.polytope hd Q.fullDimensional
  exact ⟨R,hR,hb,hcard,e Q.lower,e Q.upper,
    walk_lower_bound_transport _ _ e Q.lower Q.upper L hwidth.1 hwidth.2⟩

end Hirsch13.Polar
