import Hirsch13.Lift.PushFaces

namespace Hirsch13.Lift

theorem functional_constant_on_affineSpan {d : ℕ} (g : Vec d →ₗ[ℝ] ℝ)
    (S : Set (Vec d)) (c : ℝ) (hS : ∀ x ∈ S, g x = c)
    {x : Vec d} (hx : x ∈ affineSpan ℝ S) : g x = c := by
  refine affineSpan_induction (p := fun x => g x = c) hx hS ?_
  intro r a b e ha hb he
  change g (r • (a - b) + e) = c
  simp [map_add, map_smul, map_sub, ha, hb, he]

/-- Undoing a push towards a point in the old hull cannot lower the affine
dimension of an exposed face's vertex trace. This is the geometric part
needed for uniqueness of its old-facet label, and applies to ridges too. -/
theorem exposed_push_rank_le_oldTrace {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (q : Vec d) (hq : q ∈ P.carrier) (t : ℝ) (R : Set (Vec d)) (hRne : R.Nonempty)
    (hR : IsExposed ℝ (push P v q t).carrier R) :
    Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ (oldTrace P v q t R)) := by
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
    have hTsubR : T ⊆ R := by
      intro x hx
      have hm : pushMap v.val q t x ∈ R := hx.1.2
      simpa only [pushMap_other _ _ _ _ hx.2] using hm
    by_cases hTne : T.Nonempty
    · by_cases hvA : v.val ∈ affineSpan ℝ T
      · let A := affineSpan ℝ T
        have hpA : pushPoint v.val q t ∈ A := by
          by_cases ht : t = 0
          · simpa [pushPoint, ht] using hvA
          · obtain ⟨g, c, hb, heq⟩ := Geometry.nonempty_exposed_support (push P v q t) R hRne hR
            have hgT : ∀ x ∈ T, g x = c := fun x hx => (heq ▸ hTsubR hx).2
            have hgv : g v.val = c := functional_constant_on_affineSpan g T c hgT hvA
            have hgp : g (pushPoint v.val q t) = c := by
              have hvR : pushMap v.val q t v.val ∈ R := hvS.2
              have hpR : pushPoint v.val q t ∈ R := by simpa only [pushMap_chosen] using hvR
              exact (heq ▸ hpR).2
            have hgq : g q = c := by
              simp only [pushPoint, map_add, map_smul, smul_eq_mul, hgv] at hgp
              have hh : t * (g q - c) = 0 := by nlinarith
              exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht)
            have hbold : ∀ x ∈ P.carrier.extremePoints ℝ, g x ≤ c := by
              intro x hx
              by_cases hxv : x = v.val
              · simpa [hxv, hgv]
              · apply hb
                apply subset_convexHull ℝ ((push P v q t).generators : Set (Vec d))
                exact (mem_push_generators P v q t x).mpr (Or.inr ⟨hx, hxv⟩)
            have hqHull : q ∈ convexHull ℝ (P.carrier.extremePoints ℝ ∩ {x | g x = c}) := by
              rw [← Geometry.convexHull_inter_support _ g c hbold, P.convexHull_extremePoints]
              exact ⟨hq, hgq⟩
            have hqA : q ∈ A := by
              apply convexHull_min _ A.convex hqHull
              rintro x ⟨hx, hxc⟩
              by_cases hxv : x = v.val
              · simpa [hxv] using hvA
              · have hxR : x ∈ R := by
                  rw [heq]
                  exact ⟨subset_convexHull ℝ _ ((mem_push_generators P v q t x).mpr
                    (Or.inr ⟨hx, hxv⟩)), hxc⟩
                apply mem_affineSpan ℝ
                exact ⟨⟨hx, (show pushMap v.val q t x ∈ R from by rw [pushMap_other _ _ _ _ hxv]; exact hxR)⟩, hxv⟩
            convert A.smul_vsub_vadd_mem t hqA hvA hvA using 1 <;> simp only [pushPoint, vsub_eq_sub, vadd_eq_add] <;> module
        have hsubA : R ⊆ (A : Set (Vec d)) := by
          rw [hRshape]
          exact convexHull_min (Set.insert_subset hpA (subset_affineSpan ℝ T)) A.convex
        have hr := Submodule.finrank_mono (vectorSpan_mono ℝ hsubA)
        rw [← AffineSubspace.direction_eq_vectorSpan] at hr
        change Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (affineSpan ℝ T).direction at hr
        rw [direction_affineSpan] at hr
        change Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ S)
        rw [hST, vectorSpan_insert_eq_vectorSpan hvA]
        exact hr
      · have hr : Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ T) + 1 := by
          rw [hRshape, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
          exact finrank_vectorSpan_insert_le_set ℝ T _
        change Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ S)
        rw [hST, insert_vectorSpan_rank T hTne v.val hvA]
        exact hr
    · have hTempty : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hTne
      rw [hRshape, hTempty, insert_empty_eq, convexHull_singleton, vectorSpan_singleton, finrank_bot]
      exact Nat.zero_le _
  · have hmapS : pushMap v.val q t '' S = S := by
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

end Hirsch13.Lift
