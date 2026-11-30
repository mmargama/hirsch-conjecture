import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Connected.Basic

namespace Hirsch13.Graph

/-- A finite closed cover of a connected set gives graph routes when every
intersection met inside that set is an edge. Empty cover members are harmless. -/
theorem reachable_of_finite_closed_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (G : SimpleGraph ι) (C : ι → Set X) (s : Set X) (hs : IsPreconnected s)
    (hclosed : ∀ i, IsClosed (C i)) (hcover : s ⊆ ⋃ i, C i)
    (hstep : ∀ i j, i ≠ j → ∀ x ∈ s, x ∈ C i → x ∈ C j → G.Adj i j)
    (i j : ι) (hi : (s ∩ C i).Nonempty) (hj : (s ∩ C j).Nonempty) :
    G.Reachable i j := by
  classical
  by_contra hnot
  let A := ⋃ k : {k : ι // G.Reachable i k}, C k.val
  let B := ⋃ k : {k : ι // ¬G.Reachable i k}, C k.val
  have hA : IsClosed A := isClosed_iUnion_of_finite (fun k => hclosed k.val)
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun k => hclosed k.val)
  have hAB : s ⊆ A ∪ B := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover hx)
    by_cases hr : G.Reachable i k
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hr⟩, hk⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hr⟩, hk⟩)
  have hsA : (s ∩ A).Nonempty := by
    obtain ⟨x, hx, hxi⟩ := hi
    exact ⟨x, hx, Set.mem_iUnion.mpr ⟨⟨i, .rfl⟩, hxi⟩⟩
  have hsB : (s ∩ B).Nonempty := by
    obtain ⟨x, hx, hxj⟩ := hj
    exact ⟨x, hx, Set.mem_iUnion.mpr ⟨⟨j, hnot⟩, hxj⟩⟩
  obtain ⟨x, hxs, hxA, hxB⟩ := (isPreconnected_closed_iff.mp hs) A B hA hB hAB hsA hsB
  obtain ⟨u, hxu⟩ := Set.mem_iUnion.mp hxA
  obtain ⟨v, hxv⟩ := Set.mem_iUnion.mp hxB
  have huv : u.val ≠ v.val := by
    intro he
    exact v.property (he ▸ u.property)
  exact v.property (u.property.trans (hstep u.val v.val huv x hxs hxu hxv).reachable)

end Hirsch13.Graph
