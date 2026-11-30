import Hirsch13.Lift.OneStep
import Hirsch13.Seed

namespace Hirsch13.Lift

/-- After each of the eight geometric lifts we retain the marked bases,
the exact vertex count, and a lower bound for their facet-walk distance. -/
theorem lifted_seed_prismatoid (k : ℕ) (hk : k ≤ 8) :
    ∃ Q : Prismatoid (5 + k), Nat.card Q.polytope.Vertex = 18 + k ∧
      Q.WidthAtLeast (6 + k) := by
  induction k with
  | zero => exact ⟨seedPrismatoid, seed_vertex_count, seed_width_at_least_six⟩
  | succ k ih =>
    obtain ⟨Q, hcount, hwidth⟩ := ih (by omega)
    have hcard : 2 * (5 + k) < Nat.card Q.polytope.Vertex := by rw [hcount]; omega
    obtain ⟨N, hNcount, hNwidth⟩ := prismatoid_lift_one_step Q (by omega) hcard hwidth
    refine ⟨N, ?_, hNwidth⟩
    rw [hNcount, hcount, Nat.add_assoc]

theorem exists_prismatoid13_width14 :
    ∃ Q : Prismatoid 13, Nat.card Q.polytope.Vertex = 26 ∧ Q.WidthAtLeast 14 := by
  simpa using lifted_seed_prismatoid 8 (by decide)

end Hirsch13.Lift
