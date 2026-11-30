import Hirsch13.Geometry.Definitions
import Mathlib.Tactic

/-! Real support lemmas, independent of the concrete seed and certificate data. -/
noncomputable section
namespace Hirsch13.Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem linear_le_on_convexHull (s : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hs : ∀ x ∈ s, f x ≤ c) : ∀ x ∈ convexHull ℝ s, f x ≤ c :=
  convexHull_min hs (convex_halfSpace_le ⟨f.map_add, f.map_smul⟩ c)

/-- Equality in a supporting inequality is attained precisely by convex
combinations of its active generators. No rational-normal restriction occurs. -/
theorem convexHull_inter_support (s : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hs : ∀ x ∈ s, f x ≤ c) :
    convexHull ℝ s ∩ {x | f x = c} = convexHull ℝ (s ∩ {x | f x = c}) := by
  let active := convexHull ℝ (s ∩ {x | f x = c})
  let T : Set E := {x | f x ≤ c ∧ (f x = c → x ∈ active)}
  have hT : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    have hfx := hx.1
    have hfy := hy.1
    have habc : (a + b) * c = c := by rw [hab, one_mul]
    refine ⟨?_, ?_⟩
    · change f (a • x + b • y) ≤ c
      simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hfx),
        mul_nonneg hb (sub_nonneg.mpr hfy)]
    · intro he
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        have hye : f y = c := by simpa [ha0, hb1] using he
        simpa [ha0, hb1] using hy.2 hye
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        have hxe : f x = c := by simpa [hb0, ha1] using he
        simpa [hb0, ha1] using hx.2 hxe
      have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have he' : a * f x + b * f y = c := by
        simpa only [map_add, map_smul, smul_eq_mul] using he
      have hxe : f x = c := by
        nlinarith [mul_nonneg hb (sub_nonneg.mpr hfy)]
      have hye : f y = c := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hfx)]
      exact (convex_convexHull ℝ _) (hx.2 hxe) (hy.2 hye) ha hb hab
  have hsT : s ⊆ T := by
    intro x hx
    exact ⟨hs x hx, fun h => subset_convexHull ℝ _ ⟨hx, h⟩⟩
  apply Set.Subset.antisymm
  · intro x hx
    exact (convexHull_min hsT hT hx.1).2 hx.2
  · apply convexHull_min
    · intro x hx
      exact ⟨subset_convexHull ℝ _ hx.1, hx.2⟩
    · exact (convex_convexHull ℝ s).inter (convex_hyperplane ⟨f.map_add, f.map_smul⟩ c)

theorem convexHull_inter_two_supports (s : Set E) (f g : E →ₗ[ℝ] ℝ) (c d : ℝ)
    (hf : ∀ x ∈ s, f x ≤ c) (hg : ∀ x ∈ s, g x ≤ d) :
    (convexHull ℝ s ∩ {x | f x = c}) ∩ (convexHull ℝ s ∩ {x | g x = d}) =
      convexHull ℝ (s ∩ {x | f x = c} ∩ {x | g x = d}) := by
  have he : (convexHull ℝ s ∩ {x | f x = c}) ∩ (convexHull ℝ s ∩ {x | g x = d}) =
      (convexHull ℝ s ∩ {x | f x = c}) ∩ {x | g x = d} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    tauto
  rw [he, convexHull_inter_support s f c hf]
  exact convexHull_inter_support _ g d (fun x hx => hg x hx.1)

def dotLinear {d : ℕ} (a : Vec d) : Vec d →ₗ[ℝ] ℝ where
  toFun := dot a
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [dot, Finset.mul_sum, mul_left_comm]

theorem dot_le_on_convexHull {d : ℕ} (s : Set (Vec d)) (a : Vec d) (c : ℝ)
    (hs : ∀ x ∈ s, dot a x ≤ c) : ∀ x ∈ convexHull ℝ s, dot a x ≤ c :=
  linear_le_on_convexHull s (dotLinear a) c hs

end Hirsch13.Geometry
