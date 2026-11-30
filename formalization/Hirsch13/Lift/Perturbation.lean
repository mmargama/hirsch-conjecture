import Hirsch13.Geometry.Avoidance
import Hirsch13.Geometry.VertexExposers
import Mathlib.Topology.Instances.Matrix

open scoped Topology
noncomputable section
namespace Hirsch13.Lift

/-- Finitely many strict inequalities and nonzero values hold throughout one
actual positive-radius neighbourhood, including at the centre. -/
theorem finite_strict_nonzero_radius {ι κ : Type*} [Finite ι] [Finite κ]
    (f : ι → ℝ → ℝ) (g : κ → ℝ → ℝ)
    (hf : ∀ i, ContinuousAt (f i) 0) (hg : ∀ j, ContinuousAt (g j) 0)
    (hf0 : ∀ i, 0 < f i 0) (hg0 : ∀ j, g j 0 ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → (∀ i, 0 < f i t) ∧ ∀ j, g j t ≠ 0 := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ i, 0 < f i t) ∧ ∀ j, g j t ≠ 0 :=
    (Filter.eventually_all.mpr (fun i => continuousAt_const.eventually_lt (hf i) (hf0 i))).and
      (Filter.eventually_all.mpr (fun j => (hg j).eventually_ne (hg0 j)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨ε, hε, fun t ht => hball (by simpa [Real.dist_eq] using ht)⟩

/-- In particular, specified nonzero determinant conditions persist. -/
theorem finite_strict_determinant_radius {ι κ n : Type*} [Finite ι] [Finite κ]
    [Fintype n] [DecidableEq n] (f : ι → ℝ → ℝ)
    (A : κ → ℝ → Matrix n n ℝ)
    (hf : ∀ i, ContinuousAt (f i) 0) (hA : ∀ j, ContinuousAt (A j) 0)
    (hf0 : ∀ i, 0 < f i 0) (hA0 : ∀ j, (A j 0).det ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → (∀ i, 0 < f i t) ∧ ∀ j, (A j t).det ≠ 0 := by
  apply finite_strict_nonzero_radius f (fun j t => (A j t).det) hf _ hf0 hA0
  intro j
  exact (show Continuous (Matrix.det : Matrix n n ℝ → ℝ) from
    continuous_id.matrix_det).continuousAt.comp (hA j)

end Hirsch13.Lift
