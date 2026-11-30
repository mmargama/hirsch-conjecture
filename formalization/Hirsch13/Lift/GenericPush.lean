import Hirsch13.Lift.AffineFlatAvoidance

namespace Hirsch13.Lift

/-- Inside a convex marked face, avoid every old vertex-spanned flat which
does not contain the whole face. -/
theorem exists_generic_direction_in_face {d : ℕ} (P : Polytope d)
    (F U : Set (Vec d)) (hF : Convex ℝ F) (hU : IsOpen U) (hne : (F ∩ U).Nonempty) :
    ∃ q ∈ F ∩ U, ∀ s : Finset (Vec d), s ⊆ P.vertexHull.generators →
      ¬ affineSpan ℝ F ≤ affineSpan ℝ (s : Set (Vec d)) →
      q ∉ affineSpan ℝ (s : Set (Vec d)) := by
  classical
  let I := {s : Finset (Vec d) // s ∈ P.vertexHull.generators.powerset ∧
    ¬ affineSpan ℝ F ≤ affineSpan ℝ (s : Set (Vec d))}
  have hIfin : Finite I := by
    dsimp [I]
    exact (P.vertexHull.generators.powerset.finite_toSet.subset
      (show {s | s ∈ P.vertexHull.generators.powerset ∧
        ¬ affineSpan ℝ F ≤ affineSpan ℝ (s : Set (Vec d))} ⊆
        (P.vertexHull.generators.powerset : Set (Finset (Vec d))) from fun s hs => hs.1)).to_subtype
  letI := hIfin
  have hproper : ∀ s : I, ∃ x ∈ F, x ∉ affineSpan ℝ (s.val : Set (Vec d)) := by
    intro s
    by_contra hh
    apply s.property.2
    rw [affineSpan_le]
    simpa only [not_exists, not_and, not_not] using hh
  obtain ⟨q, hq, havoid⟩ := exists_mem_convex_neighbourhood_avoiding_flats F U hF hU hne
    (fun s : I => affineSpan ℝ (s.val : Set (Vec d))) hproper
  exact ⟨q, hq, fun s hs hspan => havoid ⟨s, Finset.mem_powerset.mpr hs, hspan⟩⟩

/-- A generic direction and the finite avoidance radius give genericity for
all sufficiently small strictly positive push parameters. -/
theorem generic_push_radius {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : Set (Vec d)) (q : Vec d)
    (hq : ∀ s : Finset (Vec d), s ⊆ P.vertexHull.generators →
      ¬ affineSpan ℝ F ≤ affineSpan ℝ (s : Set (Vec d)) →
      q ∉ affineSpan ℝ (s : Set (Vec d))) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
      ∀ s : Finset (Vec d), s ⊆ P.vertexHull.generators →
        pushPoint v.val q t ∈ affineSpan ℝ (s : Set (Vec d)) →
        affineSpan ℝ F ≤ affineSpan ℝ (s : Set (Vec d)) := by
  obtain ⟨r, hr, hball⟩ := old_spanned_flats_avoidance_radius P.vertexHull v.val
  have hc : Continuous (fun t : ℝ => pushPoint v.val q t) := by
    unfold pushPoint
    fun_prop
  have he : ∀ᶠ t in nhds (0 : ℝ), dist (pushPoint v.val q t) v.val < r := by
    exact (hc.continuousAt.dist continuousAt_const).eventually_lt continuousAt_const
      (by simpa [pushPoint] using hr)
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ε, hε, ?_⟩
  intro t ht0 htε s hs hmem
  by_contra hn
  have hqnot := hq s hs hn
  by_cases hv : v.val ∈ affineSpan ℝ (s : Set (Vec d))
  · exact hqnot ((pushPoint_mem_flat_iff _ _ _ hv t ht0.ne').mp hmem)
  · exact hball _ (hh (by simpa [Real.dist_eq, abs_of_pos ht0] using htε)) s hs hv hmem

/-- The direction is selected in the actual marked face, and the resulting
small inward pushes satisfy the precise affine-flat genericity condition. -/
theorem exists_generic_push_in_face {d k : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : Set (Vec d)) (hF : P.IsFaceDim k F) (hv : v.val ∈ F) :
    ∃ q ∈ F, ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
      ∀ s : Finset (Vec d), s ⊆ P.vertexHull.generators →
        pushPoint v.val q t ∈ affineSpan ℝ (s : Set (Vec d)) →
        affineSpan ℝ F ≤ affineSpan ℝ (s : Set (Vec d)) := by
  obtain ⟨q, hq, hqavoid⟩ := exists_generic_direction_in_face P F Set.univ
    (hF.2.1.convex (convex_convexHull ℝ _)) isOpen_univ ⟨v.val, hv, Set.mem_univ _⟩
  obtain ⟨ε, hε, hh⟩ := generic_push_radius P v F q hqavoid
  exact ⟨q, hq.1, ε, hε, hh⟩

end Hirsch13.Lift
