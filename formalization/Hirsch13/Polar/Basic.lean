import Hirsch13.Geometry.VertexHull
import Hirsch13.Geometry.Interior
import Hirsch13.Lift.Perturbation

open scoped Topology
noncomputable section
namespace Hirsch13.Polar

/-- The ordinary, one-sided polar. No absolute value is inserted. -/
def ordinaryPolar {d : ℕ} (S : Set (Vec d)) : Set (Vec d) :=
  {y | ∀ x ∈ S, dot x y ≤ 1}

theorem dot_comm {d : ℕ} (x y : Vec d) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

/-- Coordinate representation of a real linear functional. -/
def normalOfLinear {d : ℕ} (f : Vec d →ₗ[ℝ] ℝ) : Vec d := fun i => f (Pi.single i 1)

theorem dot_normalOfLinear {d : ℕ} (f : Vec d →ₗ[ℝ] ℝ) (x : Vec d) :
    dot (normalOfLinear f) x = f x := by
  calc
    dot (normalOfLinear f) x = ∑ i, x i * f (Pi.single i 1) := by
      simp only [dot, normalOfLinear]
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _
    _ = f (∑ i : Fin d, x i • (Pi.single i 1 : Vec d)) := by simp [map_sum]
    _ = f x := congrArg f (pi_eq_sum_univ' x).symm

@[simp] theorem zero_mem_ordinaryPolar {d : ℕ} (S : Set (Vec d)) : (0 : Vec d) ∈ ordinaryPolar S := by
  intro x hx
  simp [dot]

theorem ordinaryPolar_convex {d : ℕ} (S : Set (Vec d)) : Convex ℝ (ordinaryPolar S) := by
  intro x hx y hy a b ha hb hab
  intro z hz
  change (Geometry.dotLinear z) (a • x + b • y) ≤ 1
  simp only [map_add, map_smul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx z hz) ha
  have h2 := mul_le_mul_of_nonneg_left (hy z hz) hb
  change a * dot z x + b * dot z y ≤ 1
  nlinarith

theorem ordinaryPolar_isClosed {d : ℕ} (S : Set (Vec d)) : IsClosed (ordinaryPolar S) := by
  unfold ordinaryPolar
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro hx
  exact isClosed_le (Geometry.dotLinear x).toContinuousLinearMap.continuous continuous_const

/-- Membership reduces to the finite stored generators, even if redundant. -/
theorem mem_ordinaryPolar_iff_generators {d : ℕ} (P : Polytope d) (y : Vec d) :
    y ∈ ordinaryPolar P.carrier ↔ ∀ x ∈ P.generators, dot x y ≤ 1 := by
  constructor
  · intro hy x hx
    exact hy x (subset_convexHull ℝ _ hx)
  · intro hy x hx
    rw [dot_comm]
    exact Geometry.linear_le_on_convexHull (P.generators : Set (Vec d)) (Geometry.dotLinear y) 1
      (fun z hz => by simpa only [Geometry.dotLinear, dot_comm] using hy z hz) x hx

/-- Every finite primal hull has a polar neighbourhood of zero. This does not
claim boundedness, which requires zero in the primal interior. -/
theorem zero_mem_interior_ordinaryPolar {d : ℕ} (P : Polytope d) :
    (0 : Vec d) ∈ interior (ordinaryPolar P.carrier) := by
  have hh : ∀ᶠ y : Vec d in nhds 0, ∀ x : {x : Vec d // x ∈ P.generators}, dot x.val y < 1 := by
    apply Filter.eventually_all.mpr
    intro x
    exact (Geometry.dotLinear x.val).toContinuousLinearMap.continuous.continuousAt.eventually_lt continuousAt_const
      (by simp [Geometry.dotLinear, dot])
  apply mem_interior_iff_mem_nhds.mpr
  exact hh.mono (fun y hy => (mem_ordinaryPolar_iff_generators P y).mpr (fun x hx => (hy ⟨x, hx⟩).le))

/-- A ball in the primal hull bounds each coordinate of its ordinary polar. -/
theorem ordinaryPolar_bounded {d : ℕ} (P : Polytope d) (h0 : (0 : Vec d) ∈ interior P.carrier) :
    Bornology.IsBounded (ordinaryPolar P.carrier) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  apply (Metric.isBounded_iff_subset_closedBall (0 : Vec d)).mpr
  refine ⟨2 / r, ?_⟩
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 / r)).mpr
  intro i
  have hp : (Pi.single i (r / 2) : Vec d) ∈ P.carrier := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hn : (Pi.single i (-r / 2) : Vec d) ∈ P.carrier := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Pi.norm_single, Real.norm_eq_abs]
    have he : -r / 2 = -(r / 2) := by ring
    rw [he, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hplus : (r / 2) * y i ≤ 1 := by simpa [dot, Pi.single_apply] using hy _ hp
  have hminus : (-r / 2) * y i ≤ 1 := by simpa [dot, Pi.single_apply] using hy _ hn
  have hpos : y i ≤ 2 / r := (le_div_iff₀ hr).mpr (by nlinarith)
  have hneg : -y i ≤ 2 / r := (le_div_iff₀ hr).mpr (by nlinarith)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by simpa using neg_le_neg hneg, hpos⟩

theorem ordinaryPolar_isCompact {d : ℕ} (P : Polytope d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) : IsCompact (ordinaryPolar P.carrier) :=
  Metric.isCompact_of_isClosed_isBounded (ordinaryPolar_isClosed P.carrier) (ordinaryPolar_bounded P h0)

end Hirsch13.Polar
