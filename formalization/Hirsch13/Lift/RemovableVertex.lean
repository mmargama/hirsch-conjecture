import Hirsch13.Lift.PushMarked
import Mathlib.Data.Set.Card

namespace Hirsch13.Lift

/-- A finite point set with more than an affine basis contains a point whose
removal preserves its affine span. -/
theorem exists_removable_point {d : ℕ} (S : Set (Vec d)) (hS : S.Finite)
    (hne : S.Nonempty)
    (hcard : Module.finrank ℝ (vectorSpan ℝ S) + 1 < Nat.card S) :
    ∃ a ∈ S, affineSpan ℝ (S \ {a}) = affineSpan ℝ S := by
  classical
  obtain ⟨B, hBS, hspan, hB⟩ := exists_affineIndependent ℝ (Vec d) S
  have hBfin : B.Finite := hS.subset hBS
  have hBne : B.Nonempty := by
    by_contra hh
    have hBe : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hh
    have hbot : affineSpan ℝ S = ⊥ := by simpa [hBe] using hspan.symm
    obtain ⟨x, hx⟩ := hne
    have : x ∈ affineSpan ℝ S := subset_affineSpan ℝ S hx
    simpa [hbot] using this
  letI := hBfin.fintype
  letI : Nonempty B := hBne.to_subtype
  have hcB : Nat.card B = Module.finrank ℝ (vectorSpan ℝ S) + 1 := by
    rw [Nat.card_eq_fintype_card, ← hB.finrank_vectorSpan_add_one]
    rw [Subtype.range_val, ← direction_affineSpan, hspan, direction_affineSpan]
  have hex : ∃ a ∈ S, a ∉ B := by
    by_contra hn
    have hSB : S ⊆ B := by simpa only [not_exists, not_and, not_not] using hn
    have heq : S = B := Set.Subset.antisymm hSB hBS
    have hecard : Nat.card S = Nat.card B := congrArg (fun T : Set (Vec d) => Nat.card T) heq
    omega
  obtain ⟨a, haS, haB⟩ := hex
  refine ⟨a, haS, le_antisymm (affineSpan_mono ℝ Set.diff_subset) ?_⟩
  rw [← hspan]
  apply affineSpan_mono
  intro x hx
  exact ⟨hBS hx, fun he => haB ((Set.mem_singleton_iff.mp he) ▸ hx)⟩

/-- An exposed face with more vertices than an affine basis has an actual
polytope vertex that may be removed without changing the face's affine span. -/
theorem exists_removable_face_vertex {d k : ℕ} (P : Polytope d)
    (F : Set (Vec d)) (hF : P.IsFaceDim k F)
    (hcard : k + 1 < Nat.card ↥(P.carrier.extremePoints ℝ ∩ F)) :
    ∃ a : P.Vertex, a.val ∈ F ∧
      affineSpan ℝ ((P.carrier.extremePoints ℝ ∩ F) \ {a.val}) = affineSpan ℝ F := by
  have hhull : F = convexHull ℝ (P.carrier.extremePoints ℝ ∩ F) := by
    have hf' : IsExposed ℝ P.vertexHull.carrier F := by simpa using hF.2.1
    simpa [Polytope.vertexHull] using Geometry.exposed_face_determined_by_generators P.vertexHull F hf'
  have hspan : affineSpan ℝ (P.carrier.extremePoints ℝ ∩ F) = affineSpan ℝ F := by
    conv_rhs => rw [hhull]
    exact (affineSpan_convexHull _).symm
  have hrank : Module.finrank ℝ (vectorSpan ℝ (P.carrier.extremePoints ℝ ∩ F)) = k := by
    rw [← direction_affineSpan, hspan, direction_affineSpan, hF.2.2]
  have hne : (P.carrier.extremePoints ℝ ∩ F).Nonempty :=
    convexHull_nonempty_iff.mp (hhull ▸ hF.1)
  obtain ⟨a, ha, hrem⟩ := exists_removable_point _
    (P.finite_extremePoints.subset Set.inter_subset_left) hne (by simpa [hrank] using hcard)
  exact ⟨⟨a, ha.1⟩, ha.2, hrem.trans hspan⟩

end Hirsch13.Lift
