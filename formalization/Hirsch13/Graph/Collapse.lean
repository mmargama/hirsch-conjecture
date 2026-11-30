import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Hirsch13.Graph

/-- Adjacent vertices may have equal images. This contract does not require
the target simple graph to have loops. -/
def EdgeCollapsing {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)

/-- A newly created marked facet is the sole exceptional vertex. Giving it
the old base's image handles every incident edge, including later revisits. -/
theorem edgeCollapsing_of_exceptional_base {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (newBase : V) (oldBase : W) (hbase : f newBase = oldBase)
    (hfirst : ∀ x, G.Adj newBase x → f x = oldBase)
    (hother : ∀ ⦃u v⦄, u ≠ newBase → v ≠ newBase → G.Adj u v →
      f u = f v ∨ H.Adj (f u) (f v)) : EdgeCollapsing G H f := by
  intro u v huv
  by_cases hu : u = newBase
  · subst u
    exact Or.inl (hbase.trans (hfirst v huv).symm)
  by_cases hv : v = newBase
  · subst v
    exact Or.inl ((hfirst u huv.symm).trans hbase.symm)
  exact hother hu hv huv

/-- Delete each stationary image step, retaining the mapped endpoints. -/
theorem exists_projected_walk {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : EdgeCollapsing G H f) {u v : V} (p : G.Walk u v) :
    ∃ q : H.Walk (f u) (f v), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, Nat.le_refl 0⟩
  | @cons u v w huv p ih =>
    obtain ⟨q, hq⟩ := ih
    rcases hf huv with heq | hadj
    · refine ⟨q.copy heq.symm rfl, ?_⟩
      simpa only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons] using
        Nat.le_succ_of_le hq
    · exact ⟨q.cons hadj, Nat.add_le_add_right hq 1⟩

theorem reachable_image {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : EdgeCollapsing G H f) {u v : V}
    (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  obtain ⟨q, _⟩ := exists_projected_walk G H f hf p
  exact ⟨q⟩

/-- A collapsed first edge is actually deleted, giving a strict shortening. -/
theorem exists_shorter_walk_of_collapsed_first {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hf : EdgeCollapsing G H f) {u v w : V} (huv : G.Adj u v)
    (p : G.Walk v w) (heq : f u = f v) :
    ∃ q : H.Walk (f u) (f w), q.length < (p.cons huv).length := by
  obtain ⟨q, hq⟩ := exists_projected_walk G H f hf p
  refine ⟨q.copy heq.symm rfl, ?_⟩
  simpa only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons] using
    Nat.lt_succ_of_le hq

/-- Extended distance remains meaningful even when the source is disconnected. -/
theorem edist_image_le {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : EdgeCollapsing G H f) (u v : V) :
    H.edist (f u) (f v) ≤ G.edist u v := by
  change H.edist (f u) (f v) ≤ ⨅ p : G.Walk u v, (p.length : ℕ∞)
  apply le_iInf
  intro p
  obtain ⟨q, hq⟩ := exists_projected_walk G H f hf p
  exact q.edist_le.trans (by exact_mod_cast hq)

/-- The first edge earns the extra unit. Every possible first neighbour is
covered by `hfirst`; the far endpoint is fixed by `hend`. The function's value
at the starting base is unrestricted, but `hf` covers every source edge. -/
theorem walk_lower_add_one {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : EdgeCollapsing G H f)
    (newBase farBase : V) (oldBase oldFar : W) (L : ℕ)
    (hne : newBase ≠ farBase)
    (hfirst : ∀ x, G.Adj newBase x → f x = oldBase)
    (hend : f farBase = oldFar)
    (hlower : ∀ q : H.Walk oldBase oldFar, L ≤ q.length)
    (p : G.Walk newBase farBase) : L + 1 ≤ p.length := by
  obtain ⟨x, hx, tail, rfl⟩ := p.exists_eq_cons_of_ne hne
  obtain ⟨q, hq⟩ := exists_projected_walk G H f hf tail
  have hl := hlower (q.copy (hfirst x hx) hend)
  simp only [SimpleGraph.Walk.length_copy] at hl
  exact Nat.add_le_add_right (hl.trans hq) 1

/-- Reachability is an independent premise of the finite width conclusion. -/
theorem reachable_and_lower_add_one {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : EdgeCollapsing G H f)
    (newBase farBase : V) (oldBase oldFar : W) (L : ℕ)
    (hne : newBase ≠ farBase)
    (hfirst : ∀ x, G.Adj newBase x → f x = oldBase)
    (hend : f farBase = oldFar)
    (hlower : ∀ q : H.Walk oldBase oldFar, L ≤ q.length)
    (hreachable : G.Reachable newBase farBase) :
    G.Reachable newBase farBase ∧
      ∀ p : G.Walk newBase farBase, L + 1 ≤ p.length :=
  ⟨hreachable, walk_lower_add_one G H f hf newBase farBase oldBase oldFar L
    hne hfirst hend hlower⟩

/-- Reachability lifts if every old edge has a crossing in the new graph and
points with the same image can be joined. These are additional hypotheses;
edge collapse alone proves only the opposite direction of reachability. -/
theorem reachable_of_fibre_connections {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hfibre : ∀ x y, f x = f y → G.Reachable x y)
    (hedge : ∀ ⦃a b⦄, H.Adj a b →
      ∃ x y, f x = a ∧ f y = b ∧ G.Adj x y)
    {u v : V} (h : H.Reachable (f u) (f v)) : G.Reachable u v := by
  obtain ⟨p⟩ := h
  have lift : ∀ {a b} (q : H.Walk a b) (x y : V),
      f x = a → f y = b → G.Reachable x y := by
    intro a b q
    induction q with
    | nil =>
      intro x y hx hy
      exact hfibre x y (hx.trans hy.symm)
    | @cons a b c hab q ih =>
      intro x y hx hy
      obtain ⟨s, t, hs, ht, hst⟩ := hedge hab
      exact (hfibre x s (hx.trans hs.symm)).trans
        (hst.reachable.trans (ih t y ht hy))
  exact lift p u v rfl rfl

theorem reachable_iff_of_fibre_connections {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hcollapse : EdgeCollapsing G H f)
    (hfibre : ∀ x y, f x = f y → G.Reachable x y)
    (hedge : ∀ ⦃a b⦄, H.Adj a b →
      ∃ x y, f x = a ∧ f y = b ∧ G.Adj x y) (u v : V) :
    G.Reachable u v ↔ H.Reachable (f u) (f v) :=
  ⟨reachable_image G H f hcollapse,
    reachable_of_fibre_connections G H f hfibre hedge⟩

end Hirsch13.Graph
