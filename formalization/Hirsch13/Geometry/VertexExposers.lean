import Hirsch13.Geometry.SupportingFaces
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation



namespace Hirsch13.Geometry

/-- Every actual vertex of a finite real hull has a strict exposing
functional on all other stored generators, including redundant ones. -/
theorem vertex_has_strict_exposer {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    ∃ f : Vec d →L[ℝ] ℝ, ∀ x ∈ P.generators, x ≠ v.val → f x < f v.val := by
  let s : Set (Vec d) := (P.generators : Set (Vec d)) \ {v.val}
  have hconv : Convex ℝ (P.carrier \ {v.val}) :=
    ((convex_convexHull ℝ (P.generators : Set (Vec d))).mem_extremePoints_iff_convex_diff.mp
      v.property).2
  have hsub : s ⊆ P.carrier \ {v.val} := by
    rintro x ⟨hx, hne⟩
    exact ⟨subset_convexHull ℝ _ hx, hne⟩
  have hnot : v.val ∉ convexHull ℝ s := by
    intro hv
    exact (convexHull_min hsub hconv hv).2 rfl
  have hfinite : s.Finite := P.generators.finite_toSet.subset Set.diff_subset
  have hcompact : IsCompact (convexHull ℝ s) := hfinite.isCompact_convexHull
  obtain ⟨f, c, hlt, hcv⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ s) hcompact.isClosed hnot
  refine ⟨f, ?_⟩
  intro x hx hne
  exact (hlt x (subset_convexHull ℝ s ⟨hx, hne⟩)).trans hcv

end Hirsch13.Geometry
