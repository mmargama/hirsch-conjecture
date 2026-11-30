import Hirsch13.Lift.TransverseBase

namespace Hirsch13.Lift

/-- A ridge's supporting hyperplane has one more affine dimension than the
ridge itself, so it contains a genuine transverse displacement direction. -/
theorem exists_transverse_point_in_support {d : ℕ} (P : Polytope d)
    (B : Set (Vec d)) (hB : P.IsRidge B) (v : Vec d) (hv : v ∈ B)
    (g : Vec d →ₗ[ℝ] ℝ) (hg : g ≠ 0) (c : ℝ)
    (hlevel : ∀ x ∈ B, g x = c) :
    ∃ q : Vec d, g q = c ∧ q ∉ affineSpan ℝ B := by
  have hle := Geometry.support_vectorSpan_le_ker B hB.2.1 g c hlevel
  have hstrict : vectorSpan ℝ B < LinearMap.ker g := by
    apply lt_of_le_of_ne hle
    intro he
    have hh := congrArg (fun S : Submodule ℝ (Vec d) => Module.finrank ℝ S) he
    dsimp only at hh
    rw [hB.2.2.2, (Geometry.nonzero_functional_kernel_rank g hg).2] at hh
    have hd := hB.1
    omega
  obtain ⟨u, hu, hunot⟩ := SetLike.exists_of_lt hstrict
  refine ⟨u + v, ?_, ?_⟩
  · rw [map_add, (show g u = 0 from hu), hlevel v hv, zero_add]
  · intro hq
    have hh := (affineSpan ℝ B).vsub_mem_direction hq (mem_affineSpan ℝ hv)
    rw [direction_affineSpan] at hh
    exact hunot (by simpa using hh)

/-- Full dimension and exact actual-vertex count are stable even when the
one-vertex displacement points outside the old hull. -/
theorem displacement_dimension_count_stable {d : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) (v : P.Vertex) (q : Vec d) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → (push P v q t).FullDimensional ∧
      Nat.card (push P v q t).Vertex = Nat.card P.Vertex := by
  have hPv : P.vertexHull.FullDimensional := by
    change affineSpan ℝ P.vertexHull.carrier = ⊤
    rw [P.vertexHull_carrier]
    exact hP
  obtain ⟨εd, hd, hdim⟩ := fullDimensional_stable_under_perturbation P.vertexHull hPv
    (pushConfiguration P v q) (fun j => (pushConfiguration_continuous P v q j).continuousAt)
    (pushConfiguration_zero P v q)
  obtain ⟨εn, hn, hcount⟩ := vertex_count_stable_under_perturbation P.vertexHull
    P.vertexHull_irredundant (pushConfiguration P v q)
    (fun j => (pushConfiguration_continuous P v q j).continuousAt) (pushConfiguration_zero P v q)
  have hvcount : Nat.card P.vertexHull.Vertex = Nat.card P.Vertex := by
    change Nat.card {x // x ∈ P.vertexHull.carrier.extremePoints ℝ} =
      Nat.card {x // x ∈ P.carrier.extremePoints ℝ}
    rw [P.vertexHull_carrier]
  refine ⟨min εd εn, lt_min hd hn, ?_⟩
  intro t ht
  exact ⟨hdim t (ht.trans_le (min_le_left _ _)),
    (hcount t (ht.trans_le (min_le_right _ _))).trans hvcount⟩

end Hirsch13.Lift
