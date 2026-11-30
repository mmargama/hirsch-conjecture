import Hirsch13.Polar.FiniteHull
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section

namespace Hirsch13.Polar

/-- The coordinate dot pairing identifies the ambient space with its linear dual. -/
def dotDualEquiv (d : ℕ) : Vec d ≃ₗ[ℝ] Module.Dual ℝ (Vec d) where
  toFun := Geometry.dotLinear
  invFun := normalOfLinear
  map_add' u v := by
    apply LinearMap.ext
    intro x
    simp [Geometry.dotLinear, dot, add_mul, Finset.sum_add_distrib]
  map_smul' a u := by
    apply LinearMap.ext
    intro x
    simp [Geometry.dotLinear, dot, Finset.mul_sum, mul_assoc]
  left_inv u := by
    ext i
    simp [normalOfLinear, Geometry.dotLinear, dot, Pi.single_apply]
  right_inv f := by
    apply LinearMap.ext
    intro x
    exact dot_normalOfLinear f x

/-- Directions annihilating every active primal constraint. -/
def activeKernel {d : ℕ} (P : Polytope d) (y : Vec d) : Submodule ℝ (Vec d) :=
  (Submodule.span ℝ (activeNormals P y : Set (Vec d))).dualAnnihilator.comap
    (dotDualEquiv d).toLinearMap

theorem mem_activeKernel {d : ℕ} (P : Polytope d) (y z : Vec d) :
    z ∈ activeKernel P y ↔ ∀ x ∈ activeNormals P y, dot x z = 0 := by
  change (Geometry.dotLinear z) ∈ (Submodule.span ℝ (activeNormals P y : Set (Vec d))).dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h x hx
    rw [dot_comm]
    exact h x (Submodule.subset_span hx)
  · intro h
    have hh : Submodule.span ℝ (activeNormals P y : Set (Vec d)) ≤ LinearMap.ker (Geometry.dotLinear z) := by
      apply Submodule.span_le.mpr
      intro x hx
      change dot z x = 0
      rw [dot_comm]
      exact h x hx
    exact fun x hx => hh hx

theorem active_rank_add_kernel_rank {d : ℕ} (P : Polytope d) (y : Vec d) :
    Module.finrank ℝ (Submodule.span ℝ (activeNormals P y : Set (Vec d))) +
      Module.finrank ℝ (activeKernel P y) = d := by
  let W := Submodule.span ℝ (activeNormals P y : Set (Vec d))
  have he : Module.finrank ℝ (activeKernel P y) = Module.finrank ℝ W.dualAnnihilator :=
    ((dotDualEquiv d).ofSubmodule' W.dualAnnihilator).finrank_eq
  rw [he]
  simpa [W] using Subspace.finrank_add_finrank_dualAnnihilator_eq W

end Hirsch13.Polar
