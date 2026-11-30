import Hirsch13.Geometry.VertexHull
import Hirsch13.Lift.PerturbationDimension
import Hirsch13.Lift.PerturbationCount
import Hirsch13.Lift.PushFlatControl

open scoped Topology

noncomputable section
namespace Hirsch13.Lift

/-- Move one actual vertex towards a prescribed point. -/
def pushPoint {d : ℕ} (v q : Vec d) (t : ℝ) : Vec d := (1 - t) • v + t • q

def pushConfiguration {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d)
    (t : ℝ) (j : {x : Vec d // x ∈ P.vertexHull.generators}) : Vec d :=
  if j.val = v.val then pushPoint v.val q t else j.val

def push {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d) (t : ℝ) : Polytope d :=
  perturbedPolytope P.vertexHull (pushConfiguration P v q) t

theorem pushConfiguration_continuous {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d)
    (j : {x : Vec d // x ∈ P.vertexHull.generators}) :
    Continuous (fun t => pushConfiguration P v q t j) := by
  classical
  by_cases hj : j.val = v.val
  · simp only [pushConfiguration, if_pos hj, pushPoint]
    fun_prop
  · simp only [pushConfiguration, if_neg hj]
    exact continuous_const

@[simp] theorem pushConfiguration_zero {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d)
    (j : {x : Vec d // x ∈ P.vertexHull.generators}) : pushConfiguration P v q 0 j = j.val := by
  classical
  by_cases hj : j.val = v.val <;> simp [pushConfiguration, pushPoint, hj]

/-- The stored points are exactly the moved vertex and the other old actual
vertices, never an old redundant generator. -/
theorem mem_push_generators {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d)
    (t : ℝ) (y : Vec d) :
    y ∈ (push P v q t).generators ↔
      y = pushPoint v.val q t ∨ y ∈ P.carrier.extremePoints ℝ ∧ y ≠ v.val := by
  classical
  change y ∈ Finset.univ.image (pushConfiguration P v q t) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases he : j.val = v.val
    · exact Or.inl (by simp [pushConfiguration, he])
    · right
      simp only [pushConfiguration, if_neg he]
      exact ⟨(P.mem_vertexHull_generators j.val).mp j.property, he⟩
  · rintro (rfl | ⟨hy, hne⟩)
    · refine ⟨⟨v.val, (P.mem_vertexHull_generators v.val).mpr v.property⟩, Finset.mem_univ _, ?_⟩
      simp [pushConfiguration]
    · refine ⟨⟨y, (P.mem_vertexHull_generators y).mpr hy⟩, Finset.mem_univ _, ?_⟩
      simp [pushConfiguration, hne]

@[simp] theorem push_zero_carrier {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d) :
    (push P v q 0).carrier = P.carrier := by
  have hgen : (push P v q 0).generators = P.vertexHull.generators := by
    ext x
    rw [mem_push_generators, P.mem_vertexHull_generators]
    simp only [pushPoint, sub_zero, one_smul, zero_smul, add_zero]
    constructor
    · rintro (rfl | hx)
      · exact v.property
      · exact hx.1
    · intro hx
      by_cases he : x = v.val
      · exact Or.inl he
      · exact Or.inr ⟨hx, he⟩
  change convexHull ℝ ((push P v q 0).generators : Set (Vec d)) = P.carrier
  rw [hgen]
  exact P.vertexHull_carrier

/-- The push remains in the old real hull for a parameter in [0,1]. -/
theorem push_carrier_subset {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d)
    (hq : q ∈ P.carrier) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (push P v q t).carrier ⊆ P.carrier := by
  classical
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  by_cases hjv : j.val = v.val
  · simp only [pushConfiguration, if_pos hjv]
    exact (convex_convexHull ℝ (P.generators : Set (Vec d))) v.property.1 hq
      (by linarith) ht0 (by ring)
  · simp only [pushConfiguration, if_neg hjv]
    exact ((P.mem_vertexHull_generators j.val).mp j.property).1

/-- Positive radii simultaneously preserve dimension, the exact vertex count,
containment and the required avoidance of old vertex-spanned flats. This is
an actual push construction, not an assumed facet-refinement property. -/
theorem exists_small_push {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (q : Vec d) (hq : q ∈ P.carrier) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ t : ℝ, 0 ≤ t → t < ε →
      (push P v q t).FullDimensional ∧
      Nat.card (push P v q t).Vertex = Nat.card P.Vertex ∧
      (push P v q t).carrier ⊆ P.carrier ∧
      ∀ z ∈ segment ℝ v.val (pushPoint v.val q t), ∀ s : Finset (Vec d),
        s ⊆ P.vertexHull.generators → v.val ∉ affineSpan ℝ (s : Set (Vec d)) →
          z ∉ affineSpan ℝ (s : Set (Vec d)) := by
  have hPv : P.vertexHull.FullDimensional := by
    change affineSpan ℝ P.vertexHull.carrier = ⊤
    rw [P.vertexHull_carrier]
    exact hP
  have hvcount : Nat.card P.vertexHull.Vertex = Nat.card P.Vertex := by
    change Nat.card {x // x ∈ P.vertexHull.carrier.extremePoints ℝ} =
      Nat.card {x // x ∈ P.carrier.extremePoints ℝ}
    rw [P.vertexHull_carrier]
  obtain ⟨εd, hd, hdim⟩ := fullDimensional_stable_under_perturbation P.vertexHull hPv
    (pushConfiguration P v q) (fun j => (pushConfiguration_continuous P v q j).continuousAt)
    (pushConfiguration_zero P v q)
  obtain ⟨εn, hn, hcount⟩ := vertex_count_stable_under_perturbation P.vertexHull
    P.vertexHull_irredundant (pushConfiguration P v q)
    (fun j => (pushConfiguration_continuous P v q j).continuousAt) (pushConfiguration_zero P v q)
  obtain ⟨r, hr, hflat⟩ := segment_avoids_old_spanned_flats P.vertexHull v.val
  have hc : Continuous (fun t => pushPoint v.val q t) := by unfold pushPoint; fun_prop
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), dist (pushPoint v.val q t) v.val < r :=
    (hc.continuousAt.dist continuousAt_const).eventually_lt continuousAt_const
      (by simpa [pushPoint] using hr)
  obtain ⟨εf, hf, hclose⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min 1 (min εd (min εn εf)), by positivity, min_le_left _ _, ?_⟩
  intro t ht0 ht
  have ht1 : t < 1 := (lt_min_iff.mp ht).1
  have htd : |t| < εd := by rw [abs_of_nonneg ht0]; exact (lt_min_iff.mp (lt_min_iff.mp ht).2).1
  have htn : |t| < εn := by rw [abs_of_nonneg ht0]; exact
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp ht).2).2).1
  have htf : dist t 0 < εf := by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp ht).2).2).2
  exact ⟨hdim t htd, (hcount t htn).trans hvcount, push_carrier_subset P v q hq t ht0 ht1.le,
    hflat _ (hclose htf)⟩

end Hirsch13.Lift
