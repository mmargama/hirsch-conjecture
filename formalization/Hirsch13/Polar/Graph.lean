import Hirsch13.Polar.Edges
import Hirsch13.Polar.FacetEquiv
noncomputable section

namespace Hirsch13.Polar

theorem activeFace_span_eq {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier) :
    Submodule.span ℝ (activeFace P y) = Submodule.span ℝ (activeNormals P y : Set (Vec d)) := by
  rw [activeFace_eq_convexHull P y hy]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    exact convexHull_min Submodule.subset_span (Submodule.convex _)
  · exact Submodule.span_mono (subset_convexHull ℝ _)

theorem activeFace_nonempty_of_rank_pos {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier)
    (hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (activeNormals P y : Set (Vec d)))) :
    (activeFace P y).Nonempty := by
  have hne : (activeNormals P y : Set (Vec d)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Submodule.span_empty, finrank_bot] at hpos
    omega
  rw [activeFace_eq_convexHull P y hy]
  exact hne.mono (subset_convexHull ℝ _)

theorem activeFace_rank_add_one {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier) (hne : (activeFace P y).Nonempty) :
    Module.finrank ℝ (Submodule.span ℝ (activeNormals P y : Set (Vec d))) =
      Module.finrank ℝ (vectorSpan ℝ (activeFace P y)) + 1 := by
  rw [← activeFace_span_eq P y hy]
  exact span_rank_of_nonzero_level _ hne (Geometry.dotLinear y) 1 one_ne_zero
    (fun x hx => by change dot y x = 1; rw [dot_comm]; exact hx.2)

theorem activeFace_midpoint {d : ℕ} (P : Polytope d) (u v : Vec d)
    (hu : u ∈ ordinaryPolar P.carrier) (hv : v ∈ ordinaryPolar P.carrier) :
    activeFace P (polarMidpoint u v) = activeFace P u ∩ activeFace P v := by
  ext x
  constructor
  · intro hx
    have hh := (active_at_midpoint P u v hu hv x hx.1).mp hx.2
    exact ⟨⟨hx.1,hh.1⟩,⟨hx.1,hh.2⟩⟩
  · rintro ⟨hu',hv'⟩
    exact ⟨hu'.1,(active_at_midpoint P u v hu hv x hu'.1).mpr ⟨hu'.2,hv'.2⟩⟩

/-- Exact ridge/edge duality for the frozen actual facet and vertex graphs. -/
theorem facetPolarVertex_adj_iff {d : ℕ} (P : Polytope d) (hd : 2 ≤ d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) (F G : P.Facet) :
    (ordinaryPolarPolytope P h0).vertexGraph.Adj
      (facetPolarVertexEquiv P (by omega) h0 F) (facetPolarVertexEquiv P (by omega) h0 G) ↔
      P.facetGraph.Adj F G := by
  let u := facetNormal P h0 F
  let v := facetNormal P h0 G
  have hu := (facetNormal_spec P h0 F).1
  have hv := (facetNormal_spec P h0 G).1
  have he : activeFace P (polarMidpoint u v) = F.val ∩ G.val := by
    rw [activeFace_midpoint P u v hu hv, ← (facetNormal_spec P h0 F).2.2,
      ← (facetNormal_spec P h0 G).2.2]
  have hne : (facetPolarVertexEquiv P (by omega) h0 F) ≠
      (facetPolarVertexEquiv P (by omega) h0 G) ↔ F ≠ G :=
    (facetPolarVertexEquiv P (by omega) h0).injective.ne_iff
  change (_ ≠ _ ∧ _) ↔ (F ≠ G ∧ _)
  rw [hne]
  apply and_congr_right
  intro hFG
  have huv : u ≠ v := by
    intro huv
    apply hFG
    apply (facetPolarVertexEquiv P (by omega) h0).injective
    exact Subtype.ext huv
  change (∃ E, (ordinaryPolarPolytope P h0).IsFaceDim 1 E ∧ u ∈ E ∧ v ∈ E) ↔ _
  rw [polar_edge_iff_active_rank P hd h0 u v hu hv huv]
  have hm := polarMidpoint_mem P u v hu hv
  constructor
  · intro hr
    have hp : 0 < Module.finrank ℝ
        (Submodule.span ℝ (activeNormals P (polarMidpoint u v) : Set (Vec d))) := by omega
    have hneF := activeFace_nonempty_of_rank_pos P _ hm hp
    have hdim := activeFace_rank_add_one P _ hm hneF
    have hEx := activeFace_isExposed P _ hm
    rw [he] at hneF hdim hEx
    exact ⟨hd,hneF,hEx,by omega⟩
  · intro hR
    have hneF : (activeFace P (polarMidpoint u v)).Nonempty := he.symm ▸ hR.2.1
    have hh := activeFace_rank_add_one P _ hm hneF
    rw [he,hR.2.2.2] at hh
    omega

def facetPolarVertexGraphIso {d : ℕ} (P : Polytope d) (hd : 2 ≤ d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) :
    P.facetGraph ≃g (ordinaryPolarPolytope P h0).vertexGraph where
  toEquiv := facetPolarVertexEquiv P (by omega) h0
  map_rel_iff' := by intro F G; exact facetPolarVertex_adj_iff P hd h0 F G

end Hirsch13.Polar
