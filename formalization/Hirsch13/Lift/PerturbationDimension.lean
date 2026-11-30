import Hirsch13.Lift.PerturbationVertices
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped Topology
noncomputable section
namespace Hirsch13.Lift

theorem affineIndependence_stable {d : ℕ} {ι : Type*} [Finite ι]
    (p : ℝ → ι → Vec d) (hp : ∀ i, ContinuousAt (fun t => p t i) 0)
    (h0 : AffineIndependent ℝ (p 0)) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → AffineIndependent ℝ (p t) := by
  have hc : ContinuousAt p 0 := continuousAt_pi.mpr hp
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), AffineIndependent ℝ (p t) :=
    hc.preimage_mem_nhds (isOpen_setOf_affineIndependent.mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨ε, hε, fun t ht => hball (by simpa [Real.dist_eq] using ht)⟩

/-- An actual affine basis is selected from the old generators; openness of
its affine independence proves full dimensionality after perturbation. -/
theorem fullDimensional_stable_under_perturbation {d : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) (q : ℝ → {x : Vec d // x ∈ P.generators} → Vec d)
    (hq : ∀ j, ContinuousAt (fun t => q t j) 0) (hq0 : ∀ j, q 0 j = j.val) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → (perturbedPolytope P q t).FullDimensional := by
  classical
  have hgen : affineSpan ℝ (P.generators : Set (Vec d)) = ⊤ := by
    rw [← affineSpan_convexHull]
    exact hP
  obtain ⟨s, hs, b, hb⟩ := AffineBasis.exists_affine_subbasis hgen
  letI : Fintype s := (P.generators.finite_toSet.subset hs).fintype
  let p : ℝ → s → Vec d := fun t x => q t ⟨x.val, hs x.property⟩
  have hp0 : p 0 = b := by
    rw [hb]
    funext x
    exact hq0 _
  obtain ⟨ε, hε, hstable⟩ := affineIndependence_stable p (fun x => hq _) (hp0.symm ▸ b.ind)
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have hspan := (hstable t ht).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    b.card_eq_finrank_add_one
  apply top_unique
  rw [← hspan]
  apply affineSpan_mono
  rintro x ⟨i, rfl⟩
  apply subset_convexHull ℝ ((perturbedPolytope P q t).generators : Set (Vec d))
  simp [perturbedPolytope, p]

end Hirsch13.Lift
