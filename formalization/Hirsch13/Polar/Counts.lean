import Hirsch13.Polar.FacetEquiv
import Hirsch13.Polar.Bipolar
noncomputable section
namespace Hirsch13.Polar

/-- Reverse polarity and the proved bipolar identity give the other actual
face correspondence, without assuming a duality theorem. -/
def vertexPolarFacetEquiv {d : ℕ} (P : Polytope d) (hd : 0 < d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) :
    P.Vertex ≃ (ordinaryPolarPolytope P h0).Facet := by
  let Q := ordinaryPolarPolytope P h0
  let hQ := ordinaryPolarPolytope_zero_interior P h0
  have he : (ordinaryPolarPolytope Q hQ).carrier.extremePoints ℝ = P.carrier.extremePoints ℝ := by
    rw [ordinaryPolarPolytope_bipolar_carrier]
  exact (Equiv.setCongr he).symm.trans (facetPolarVertexEquiv Q hd hQ).symm

theorem polar_facet_count {d : ℕ} (P : Polytope d) (hd : 0 < d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) :
    Nat.card (ordinaryPolarPolytope P h0).Facet = Nat.card P.Vertex :=
  Nat.card_congr (vertexPolarFacetEquiv P hd h0).symm

theorem polar_vertex_count {d : ℕ} (P : Polytope d) (hd : 0 < d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) :
    Nat.card (ordinaryPolarPolytope P h0).Vertex = Nat.card P.Facet :=
  Nat.card_congr (facetPolarVertexEquiv P hd h0).symm

end Hirsch13.Polar
