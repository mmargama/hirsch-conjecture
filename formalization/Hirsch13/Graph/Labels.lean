import Mathlib.Combinatorics.SimpleGraph.Walk
import Mathlib.Tactic

namespace Hirsch13.Graph

/-- Labels growing by at most one across every edge give a walk lower bound.
This lemma says nothing about the existence of a walk. -/
theorem label_le_add_length {V : Type*} (G : SimpleGraph V) (D : V → ℕ)
    (hstep : ∀ {u v}, G.Adj u v → D v ≤ D u + 1)
    {u v : V} (w : G.Walk u v) : D v ≤ D u + w.length := by
  induction w with
  | nil => simp
  | @cons u v w h p ih =>
    have hs := hstep h
    simp only [SimpleGraph.Walk.length_cons]
    omega

end Hirsch13.Graph
