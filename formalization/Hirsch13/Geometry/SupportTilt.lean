import Hirsch13.Geometry.FiniteHull

namespace Hirsch13.Geometry

/-- Tilt a finite system until the first positive constraint becomes tight.
Previously tight constraints stay tight because their tilt coefficients vanish. -/
theorem finite_support_tilt {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hzero : ∀ i, a i = 0 → b i = 0)
    (hpos : ∃ i, 0 < b i) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, t * b i ≤ a i) ∧
      ∃ i, 0 < b i ∧ t * b i = a i := by
  classical
  let s := Finset.univ.filter (fun i => 0 < b i)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun i => a i / b i) hs
  have hbj : 0 < b j := (Finset.mem_filter.mp hj).2
  have haj : 0 < a j := by
    have hne : a j ≠ 0 := fun hz => (ne_of_gt hbj) (hzero j hz)
    exact lt_of_le_of_ne (ha j) hne.symm
  refine ⟨a j / b j, div_pos haj hbj, ?_, j, hbj, ?_⟩
  · intro i
    by_cases hbi : 0 < b i
    · exact (le_div_iff₀ hbi).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (div_pos haj hbj))
        (le_of_not_gt hbi)).trans (ha i)
  · exact div_mul_cancel₀ (a j) (ne_of_gt hbj)

end Hirsch13.Geometry
