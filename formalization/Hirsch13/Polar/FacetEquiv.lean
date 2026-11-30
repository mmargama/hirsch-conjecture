import Hirsch13.Polar.Facets

noncomputable section

namespace Hirsch13.Polar

/-- The unit normal chosen from a proved supporting functional. -/
def facetNormal {d : ℕ} (P : Polytope d) (h0 : (0 : Vec d) ∈ interior P.carrier)
    (F : P.Facet) : Vec d := (exists_normalised_facet_normal P h0 F).choose

theorem facetNormal_spec {d : ℕ} (P : Polytope d) (h0 : (0 : Vec d) ∈ interior P.carrier)
    (F : P.Facet) : facetNormal P h0 F ∈ ordinaryPolar P.carrier ∧
      facetNormal P h0 F ≠ 0 ∧ F.val = activeFace P (facetNormal P h0 F) :=
  (exists_normalised_facet_normal P h0 F).choose_spec

def facetToPolarVertex {d : ℕ} (P : Polytope d) (h0 : (0 : Vec d) ∈ interior P.carrier)
    (F : P.Facet) : (ordinaryPolarPolytope P h0).Vertex := by
  refine ⟨facetNormal P h0 F, ?_⟩
  rw [ordinaryPolarPolytope_carrier]
  exact facet_normal_extreme P F _ (facetNormal_spec P h0 F).1 (facetNormal_spec P h0 F).2.2

def polarVertexToFacet {d : ℕ} (P : Polytope d) (hd : 0 < d)
    (h0 : (0 : Vec d) ∈ interior P.carrier)
    (v : (ordinaryPolarPolytope P h0).Vertex) : P.Facet := by
  refine ⟨activeFace P v.val, activeFace_isFacet_of_extreme P hd v.val ?_⟩
  have he : (ordinaryPolarPolytope P h0).carrier.extremePoints ℝ =
      (ordinaryPolar P.carrier).extremePoints ℝ := by rw [ordinaryPolarPolytope_carrier]
  exact (Set.ext_iff.mp he v.val).mp v.property

/-- Exact bijection between actual primal facets and actual vertices of the
finite ordinary polar. -/
def facetPolarVertexEquiv {d : ℕ} (P : Polytope d) (hd : 0 < d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) : P.Facet ≃ (ordinaryPolarPolytope P h0).Vertex where
  toFun := facetToPolarVertex P h0
  invFun := polarVertexToFacet P hd h0
  left_inv F := by
    apply Subtype.ext
    exact (facetNormal_spec P h0 F).2.2.symm
  right_inv v := by
    apply Subtype.ext
    let F := polarVertexToFacet P hd h0 v
    have hs : Submodule.span ℝ F.val = ⊤ :=
      facet_point_span_top P F (Geometry.dotLinear v.val) 1 one_ne_zero
        (fun x hx => by change dot v.val x = 1; rw [dot_comm]; exact hx.2)
    apply eq_of_dot_eq_on_spanning F.val hs
    intro x hx
    have h1 : dot x (facetNormal P h0 F) = 1 := ((facetNormal_spec P h0 F).2.2 ▸ hx).2
    exact h1.trans hx.2.symm

end Hirsch13.Polar
