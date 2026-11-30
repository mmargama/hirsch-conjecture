import Hirsch13.Lift.RemovableVertex
import Mathlib.Data.Set.Card

noncomputable section
namespace Hirsch13.Prismatoid

theorem bases_disjoint {d : ℕ} (Q : Prismatoid d) : Disjoint Q.lower.val Q.upper.val := by
  obtain ⟨a, ha, l, h, hlh, hb, hl, hu⟩ := Q.parallel
  rw [Set.disjoint_left]
  intro x hxL hxU
  have hx1 : dot a x = l := (hl ▸ hxL).2
  have hx2 : dot a x = h := (hu ▸ hxU).2
  linarith

/-- Every actual vertex belongs to exactly one marked base. -/
theorem base_vertex_count {d : ℕ} (Q : Prismatoid d) :
    Nat.card Q.polytope.Vertex =
      Nat.card ↥(Q.polytope.carrier.extremePoints ℝ ∩ Q.lower.val) +
      Nat.card ↥(Q.polytope.carrier.extremePoints ℝ ∩ Q.upper.val) := by
  have hpartition : Q.polytope.carrier.extremePoints ℝ =
      (Q.polytope.carrier.extremePoints ℝ ∩ Q.lower.val) ∪
      (Q.polytope.carrier.extremePoints ℝ ∩ Q.upper.val) := by
    ext x
    constructor
    · intro hx
      rcases Q.covers ⟨x, hx⟩ with hL | hU
      · exact Or.inl ⟨hx, hL⟩
      · exact Or.inr ⟨hx, hU⟩
    · rintro (hx | hx) <;> exact hx.1
  change (Q.polytope.carrier.extremePoints ℝ).ncard = _
  calc
    _ = ((Q.polytope.carrier.extremePoints ℝ ∩ Q.lower.val) ∪
      (Q.polytope.carrier.extremePoints ℝ ∩ Q.upper.val)).ncard := congrArg Set.ncard hpartition
    _ = _ := Set.ncard_union_eq (Q.bases_disjoint.mono Set.inter_subset_right Set.inter_subset_right)
      (Q.polytope.finite_extremePoints.subset Set.inter_subset_left)
      (Q.polytope.finite_extremePoints.subset Set.inter_subset_left)

/-- Reverse the names and signs of the marked supporting levels. -/
def swap {d : ℕ} (Q : Prismatoid d) : Prismatoid d where
  polytope := Q.polytope
  fullDimensional := Q.fullDimensional
  lower := Q.upper
  upper := Q.lower
  distinct := Q.distinct.symm
  parallel := by
    obtain ⟨a, ha, l, h, hlh, hb, hl, hu⟩ := Q.parallel
    have hn : ∀ x : Vec d, dot (-a) x = -dot a x := by
      intro x
      simp [dot, Finset.sum_neg_distrib]
    refine ⟨-a, neg_ne_zero.mpr ha, -h, -l, neg_lt_neg hlh, ?_, ?_, ?_⟩
    · intro x hx
      rw [hn]
      exact ⟨neg_le_neg (hb x hx).2, neg_le_neg (hb x hx).1⟩
    · simpa only [hn, neg_inj] using hu
    · simpa only [hn, neg_inj] using hl
  covers := by
    intro v
    exact Set.union_comm Q.lower.val Q.upper.val ▸ Q.covers v

theorem widthAtLeast_swap {d L : ℕ} (Q : Prismatoid d) (hQ : Q.WidthAtLeast L) :
    Q.swap.WidthAtLeast L := by
  refine ⟨hQ.1.symm, ?_⟩
  intro w
  simpa using hQ.2 w.reverse

/-- If there are more than twice the dimension many vertices, orient the
larger base as the lower one without changing the polytope or width bound. -/
theorem exists_orientation_with_large_lower {d L : ℕ} (Q : Prismatoid d)
    (hcard : 2 * d < Nat.card Q.polytope.Vertex) (hwidth : Q.WidthAtLeast L) :
    ∃ R : Prismatoid d, R.polytope = Q.polytope ∧ R.WidthAtLeast L ∧
      d < Nat.card ↥(R.polytope.carrier.extremePoints ℝ ∩ R.lower.val) := by
  by_cases hL : d < Nat.card ↥(Q.polytope.carrier.extremePoints ℝ ∩ Q.lower.val)
  · exact ⟨Q, rfl, hwidth, hL⟩
  · refine ⟨Q.swap, rfl, Q.widthAtLeast_swap hwidth, ?_⟩
    change d < Nat.card ↥(Q.polytope.carrier.extremePoints ℝ ∩ Q.upper.val)
    have hc := Q.base_vertex_count
    omega

end Hirsch13.Prismatoid
