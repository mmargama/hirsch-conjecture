import Hirsch13.Graph.Collapse
import Hirsch13.Graph.ClosedCover
import Hirsch13.Geometry.SupportingFaces
import Hirsch13.Geometry.Boundary
import Hirsch13.Geometry.BadIntersections
import Hirsch13.Geometry.Avoidance
import Hirsch13.Geometry.Radial
import Hirsch13.Geometry.Interior

namespace Hirsch13.Geometry

/-- With the nonempty-ridge convention, dimension one has no ridge edges.
Any general facet-connectivity theorem must therefore assume `2 ≤ d`. -/
theorem one_dimensional_facetGraph_eq_bot (P : Polytope 1) :
    P.facetGraph = ⊥ := by
  ext F G
  simp [Polytope.facetGraph, Polytope.IsRidge]

theorem one_dimensional_facets_not_reachable (P : Polytope 1)
    (F G : P.Facet) (hne : F ≠ G) : ¬P.facetGraph.Reachable F G := by
  rw [one_dimensional_facetGraph_eq_bot, SimpleGraph.reachable_bot]
  exact hne

/-- A geometric adapter for the narrower, per-construction reachability route.
The same-image connections and edge preimages are proof obligations about
actual geometric facets. No existence of a lift or of either property is
asserted here. -/
theorem prismatoid_width_gain_of_facet_connections {d e : ℕ}
    (old : Prismatoid d) (new : Prismatoid e) (L : ℕ)
    (f : new.polytope.Facet → old.polytope.Facet)
    (hcollapse : Graph.EdgeCollapsing new.polytope.facetGraph old.polytope.facetGraph f)
    (hbase : f new.lower = old.lower) (hend : f new.upper = old.upper)
    (hfirst : ∀ F, new.polytope.facetGraph.Adj new.lower F → f F = old.lower)
    (hfibre : ∀ F G, f F = f G → new.polytope.facetGraph.Reachable F G)
    (hedge : ∀ ⦃F G⦄, old.polytope.facetGraph.Adj F G →
      ∃ F' G', f F' = F ∧ f G' = G ∧ new.polytope.facetGraph.Adj F' G')
    (hwidth : old.WidthAtLeast L) : new.WidthAtLeast (L + 1) := by
  have hr : old.polytope.facetGraph.Reachable (f new.lower) (f new.upper) := by
    rw [hbase, hend]
    exact hwidth.1
  refine ⟨Graph.reachable_of_fibre_connections new.polytope.facetGraph
    old.polytope.facetGraph f hfibre hedge hr, ?_⟩
  exact Graph.walk_lower_add_one new.polytope.facetGraph old.polytope.facetGraph
    f hcollapse new.lower new.upper old.lower old.upper L new.distinct hfirst hend hwidth.2

/-- A geometric route criterion: the connected set must be covered by actual
facets and may meet two distinct facets only along a genuine ridge. Existence
of such a set is still a separate geometric obligation. -/
theorem facet_reachable_of_preconnected_cover {d : ℕ} (P : Polytope d)
    (s : Set (Vec d)) (hs : IsPreconnected s) (hcover : s ⊆ ⋃ F : P.Facet, F.val)
    (hinter : ∀ F G : P.Facet, F ≠ G → ∀ x ∈ s,
      x ∈ F.val → x ∈ G.val → P.IsRidge (F.val ∩ G.val))
    (F G : P.Facet) (hF : (s ∩ F.val).Nonempty) (hG : (s ∩ G.val).Nonempty) :
    P.facetGraph.Reachable F G := by
  letI : Finite P.Facet := finite_facets P
  apply Graph.reachable_of_finite_closed_cover P.facetGraph (fun H => H.val) s hs
    (fun H => H.property.2.2.1.isClosed P.carrier_isCompact.isClosed) hcover ?_ F G hF hG
  intro H K hne x hxs hxH hxK
  exact ⟨hne, hinter H K hne x hxs hxH hxK⟩

end Hirsch13.Geometry

open scoped Topology
namespace Hirsch13.Geometry

/-- Global facet reachability, with nonempty interior exposed as the final
finite-dimensional geometry input. The graph uses actual ridge intersections. -/
theorem facet_reachable_of_interior_nonempty {d : ℕ} (P : Polytope d) (hd : 2 ≤ d)
    (hP : P.FullDimensional) (hint : (interior P.carrier).Nonempty) (F G : P.Facet) :
    P.facetGraph.Reachable F G := by
  classical
  letI : Finite P.Facet := finite_facets P
  obtain ⟨c, hc⟩ := hint
  let B := {fg : P.Facet × P.Facet // fg.1 ≠ fg.2 ∧ ¬P.IsRidge (fg.1.val ∩ fg.2.val)}
  let S : Option B → Submodule ℝ (Vec d) := fun i => match i with
    | none => ⊥
    | some b => Submodule.span ℝ ((fun x => x - c) '' (b.val.1.val ∩ b.val.2.val))
  have hS : ∀ i, Module.finrank ℝ (S i) + 2 ≤ d := by
    intro i
    cases i with
    | none => simpa [S] using hd
    | some b => exact nonridge_cone_codim_two P hd b.val.1 b.val.2 b.property.1 b.property.2 c
  let H := Homeomorph.addRight c
  let K : Set (Vec d) := H ⁻¹' P.carrier
  have hK : Convex ℝ K := by
    exact (convex_convexHull ℝ (P.generators : Set (Vec d))).affine_preimage
      (AffineEquiv.vaddConst ℝ c).toAffineMap
  have h0 : K ∈ 𝓝 0 := by
    have ht : Filter.Tendsto H (𝓝 0) (𝓝 c) := by
      simpa [ContinuousAt, H] using (H.continuous.continuousAt (x := 0))
    exact ht (mem_interior_iff_mem_nhds.mp hc)
  have hb : Bornology.IsBounded K :=
    (H.isCompact_preimage.mpr P.carrier_isCompact).isBounded
  have hfront : frontier K = H ⁻¹' frontier P.carrier :=
    (H.preimage_frontier P.carrier).symm
  have choosePoint : ∀ J : P.Facet, ∃ x : Vec d,
      H x ∈ J.val ∧ x ∈ frontier K ∧ ∀ i, x ∉ S i := by
    intro J
    have hJ : Convex ℝ (H ⁻¹' J.val) :=
      (J.property.2.2.1.convex (convex_convexHull ℝ _)).affine_preimage
        (AffineEquiv.vaddConst ℝ c).toAffineMap
    have hJne : (H ⁻¹' J.val).Nonempty := by
      obtain ⟨x, hx⟩ := J.property.2.1
      exact ⟨x - c, by simpa [H] using hx⟩
    have hw : ∀ i, ∃ x ∈ H ⁻¹' J.val, x ∉ S i := by
      intro i
      obtain ⟨x, hx, hxi⟩ := facet_has_point_outside_shifted_subspace P J (S i) (hS i) c
      exact ⟨x - c, by simpa [H] using hx, hxi⟩
    obtain ⟨x, hx, hxi⟩ := exists_mem_convex_avoiding_subspaces
      (H ⁻¹' J.val) hJ hJne S hw
    refine ⟨x, hx, ?_, hxi⟩
    rw [hfront]
    exact facet_subset_frontier P hP J hx
  obtain ⟨x, hxF, hxfront, hxavoid⟩ := choosePoint F
  obtain ⟨y, hyG, hyfront, hyavoid⟩ := choosePoint G
  obtain ⟨s, hs, hxs, hys, hsavoid⟩ :=
    exists_preconnected_avoiding_subspaces S hS x y hxavoid hyavoid
  have hs0 : ∀ z ∈ s, z ≠ 0 := by
    intro z hz he
    have hh := hsavoid z hz none
    exact hh (by simp [S, he])
  obtain ⟨t, ht, htfront, hxt, hyt, htavoid⟩ :=
    radial_preconnected_route K hK h0 hb S s hs hs0 hsavoid x y hxfront hyfront hxs hys
  apply facet_reachable_of_preconnected_cover P (H '' t) (ht.image H H.continuous.continuousOn)
    ?_ ?_ F G ⟨H x, ⟨x, hxt, rfl⟩, hxF⟩ ⟨H y, ⟨y, hyt, rfl⟩, hyG⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply frontier_subset_facets_of_interior_nonempty P hP ⟨c, hc⟩
    have hh := htfront hz
    rwa [hfront] at hh
  · intro J L hne z hz hzJ hzL
    by_contra hbad
    obtain ⟨u, hu, rfl⟩ := hz
    let b : B := ⟨(J, L), hne, hbad⟩
    apply htavoid u hu (some b)
    apply Submodule.subset_span
    refine ⟨H u, ⟨hzJ, hzL⟩, ?_⟩
    simp [H]

end Hirsch13.Geometry

namespace Hirsch13.Geometry

/-- Every pair of actual facets of a full-dimensional finite real polytope
in dimension at least two is joined by a walk through genuine ridges. -/
theorem facet_reachable {d : ℕ} (P : Polytope d) (hd : 2 ≤ d)
    (hP : P.FullDimensional) (F G : P.Facet) : P.facetGraph.Reachable F G :=
  facet_reachable_of_interior_nonempty P hd hP (interior_nonempty_of_fullDimensional P hP) F G

/-- The lifting adapter now obtains new-base reachability from genuine
polytope geometry. Its remaining hypotheses concern the constructed facet
map and its exceptional first edges. -/
theorem prismatoid_width_gain {d e : ℕ} (old : Prismatoid d) (new : Prismatoid e)
    (he : 2 ≤ e) (L : ℕ) (f : new.polytope.Facet → old.polytope.Facet)
    (hcollapse : Graph.EdgeCollapsing new.polytope.facetGraph old.polytope.facetGraph f)
    (hbase : f new.lower = old.lower) (hend : f new.upper = old.upper)
    (hfirst : ∀ F, new.polytope.facetGraph.Adj new.lower F → f F = old.lower)
    (hwidth : old.WidthAtLeast L) : new.WidthAtLeast (L + 1) := by
  refine ⟨facet_reachable new.polytope he new.fullDimensional new.lower new.upper, ?_⟩
  exact Graph.walk_lower_add_one new.polytope.facetGraph old.polytope.facetGraph
    f hcollapse new.lower new.upper old.lower old.upper L new.distinct hfirst hend hwidth.2

end Hirsch13.Geometry
