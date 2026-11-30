import Hirsch13.Geometry.FacetExtension
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

namespace Hirsch13.Geometry

/-- Every actual facet lies on the topological boundary. -/
theorem facet_subset_frontier {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (F : P.Facet) : F.val ⊆ frontier P.carrier := by
  obtain ⟨f, hf, c, hbound, heq⟩ := facet_support_nonzero P hP F
  let l := f.toContinuousLinearMap
  have hl : l ≠ 0 := by
    intro hz
    apply hf
    exact congrArg ContinuousLinearMap.toLinearMap hz
  intro x hx
  refine ⟨subset_closure (F.property.2.2.1.subset hx), ?_⟩
  intro hxi
  have hopen : IsOpen (l '' interior P.carrier) :=
    l.isOpenMap_of_ne_zero hl _ isOpen_interior
  have hsub : l '' interior P.carrier ⊆ Set.Iic c := by
    rintro _ ⟨y, hy, rfl⟩
    exact hbound y (interior_subset hy)
  have hlt : l x ∈ interior (Set.Iic c) :=
    interior_maximal hsub hopen ⟨x, hxi, rfl⟩
  rw [interior_Iic] at hlt
  have hxc : l x = c := (heq ▸ hx).2
  exact (ne_of_lt hlt) hxc

/-- Boundary coverage follows from a supporting functional and the proved
extension of nonempty proper exposed faces to facets. -/
theorem frontier_subset_facets_of_interior_nonempty {d : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) (hint : (interior P.carrier).Nonempty) :
    frontier P.carrier ⊆ ⋃ F : P.Facet, F.val := by
  intro x hx
  have hc := convex_convexHull ℝ (P.generators : Set (Vec d))
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hx.2
  have hbound : ∀ y ∈ P.carrier, f y ≤ f x := by
    have hcl : closure (interior P.carrier) = P.carrier :=
      (hc.closure_interior_eq_closure_of_nonempty_interior hint).trans
        P.carrier_isCompact.isClosed.closure_eq
    intro y hy
    exact le_on_closure (fun z hz => (hf z hz).le) f.continuous.continuousOn
      continuousOn_const (hcl ▸ hy)
  let H : Set (Vec d) := P.carrier ∩ {y | f y = f x}
  have hxH : x ∈ H :=
    ⟨P.carrier_isCompact.isClosed.closure_eq ▸ hx.1, rfl⟩
  have hH : IsExposed ℝ P.carrier H :=
    support_isExposed (P.generators : Set (Vec d)) f (f x)
      (fun y hy => hbound y (subset_convexHull ℝ _ hy))
  have hproper : H ≠ P.carrier := by
    obtain ⟨p, hp⟩ := hint
    intro he
    have hpH : p ∈ H := he ▸ interior_subset hp
    exact (ne_of_lt (hf p hp)) hpH.2
  obtain ⟨F, hHF⟩ := exists_facet_containing_proper_exposed P hP H ⟨x, hxH⟩ hH hproper
  exact Set.mem_iUnion.mpr ⟨F, hHF hxH⟩

end Hirsch13.Geometry
