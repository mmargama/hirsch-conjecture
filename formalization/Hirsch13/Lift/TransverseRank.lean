import Hirsch13.Lift.PushMarked

namespace Hirsch13.Lift

/-- The precise genericity needed for a subsequent one-vertex transverse move.
It quantifies over subsets of actual old vertices other than the chosen one. -/
def GenericFaceVertex {d : ℕ} (P : Polytope d) (v : P.Vertex) (F : Set (Vec d)) : Prop :=
  ∀ S : Set (Vec d), S ⊆ P.carrier.extremePoints ℝ \ {v.val} →
    v.val ∈ affineSpan ℝ S → affineSpan ℝ F ≤ affineSpan ℝ S

/-- For an arbitrary one-vertex displacement, either a new exposed face has
no larger rank than its old trace, or that trace spans the marked face. -/
theorem transverse_trace_rank_or_marked_span {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : Set (Vec d)) (hgen : GenericFaceVertex P v F) (q : Vec d) (t : ℝ)
    (R : Set (Vec d)) (hRne : R.Nonempty) (hR : IsExposed ℝ (push P v q t).carrier R) :
    Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ (oldTrace P v q t R)) ∨
      affineSpan ℝ F ≤ affineSpan ℝ (oldTrace P v q t R) := by
  let S := oldTrace P v q t R
  have hHull : R = convexHull ℝ (pushMap v.val q t '' S) :=
    exposed_push_hull_trace P v q t R hRne hR
  by_cases hvS : v.val ∈ S
  · let T := S \ {v.val}
    have hST : S = insert v.val T := by
      ext x
      simp only [T, Set.mem_diff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · intro hx
        by_cases he : x = v.val
        · exact Or.inl he
        · exact Or.inr ⟨hx, he⟩
      · rintro (rfl | hx)
        · exact hvS
        · exact hx.1
    have hmapT : pushMap v.val q t '' T = T := by
      apply Set.Subset.antisymm
      · rintro y ⟨x, hx, rfl⟩
        simpa only [pushMap_other _ _ _ _ hx.2] using hx
      · intro x hx
        exact ⟨x, hx, pushMap_other _ _ _ _ hx.2⟩
    have hRshape : R = convexHull ℝ (insert (pushPoint v.val q t) T) := by
      rw [hHull, hST, Set.image_insert_eq, pushMap_chosen, hmapT]
    by_cases hTne : T.Nonempty
    · by_cases hvA : v.val ∈ affineSpan ℝ T
      · right
        exact (hgen T (fun x hx => ⟨hx.1.1, hx.2⟩) hvA).trans
          (affineSpan_mono ℝ Set.diff_subset)
      · left
        have hr : Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ T) + 1 := by
          rw [hRshape, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
          exact finrank_vectorSpan_insert_le_set ℝ T _
        change Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ S)
        rw [hST, insert_vectorSpan_rank T hTne v.val hvA]
        exact hr
    · left
      have hTempty : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hTne
      rw [hRshape, hTempty, insert_empty_eq, convexHull_singleton, vectorSpan_singleton, finrank_bot]
      exact Nat.zero_le _
  · left
    have hmapS : pushMap v.val q t '' S = S := by
      apply Set.Subset.antisymm
      · rintro y ⟨x, hx, rfl⟩
        have hxv : x ≠ v.val := fun he => hvS (he ▸ hx)
        simpa only [pushMap_other _ _ _ _ hxv] using hx
      · intro x hx
        have hxv : x ≠ v.val := fun he => hvS (he ▸ hx)
        exact ⟨x, hx, pushMap_other _ _ _ _ hxv⟩
    have he : vectorSpan ℝ R = vectorSpan ℝ S := by
      rw [hHull, hmapS, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    exact le_of_eq (congrArg (fun W : Submodule ℝ (Vec d) => Module.finrank ℝ W) he)

/-- Faces no larger than the marked face cannot gain rank over their old
trace. In particular, when the marked face is a ridge, this handles every
new ridge, not merely ridges adjacent to the new base. -/
theorem transverse_trace_rank_of_le_marked_rank {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : Set (Vec d)) (hgen : GenericFaceVertex P v F) (q : Vec d) (t : ℝ)
    (R : Set (Vec d)) (hRne : R.Nonempty) (hR : IsExposed ℝ (push P v q t).carrier R)
    (hr : Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ F)) :
    Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ (oldTrace P v q t R)) := by
  rcases transverse_trace_rank_or_marked_span P v F hgen q t R hRne hR with hh | hh
  · exact hh
  · have hl := Submodule.finrank_mono (AffineSubspace.direction_le hh)
    rw [direction_affineSpan, direction_affineSpan] at hl
    exact hr.trans hl

end Hirsch13.Lift
