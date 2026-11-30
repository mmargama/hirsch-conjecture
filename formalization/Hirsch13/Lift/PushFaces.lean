import Hirsch13.Lift.Pushing
import Hirsch13.Geometry.FacetExtension

noncomputable section
namespace Hirsch13.Lift

def pushMap {d : ℕ} (v q : Vec d) (t : ℝ) (x : Vec d) : Vec d :=
  if x = v then pushPoint v q t else x

@[simp] theorem pushMap_chosen {d : ℕ} (v q : Vec d) (t : ℝ) :
    pushMap v q t v = pushPoint v q t := by simp [pushMap]

theorem pushMap_other {d : ℕ} (v q : Vec d) (t : ℝ) (x : Vec d) (hx : x ≠ v) :
    pushMap v q t x = x := by simp [pushMap, hx]

def oldTrace {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d) (t : ℝ)
    (R : Set (Vec d)) : Set (Vec d) :=
  P.carrier.extremePoints ℝ ∩ pushMap v.val q t ⁻¹' R

theorem push_generators_eq_image {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d) (t : ℝ) :
    ((push P v q t).generators : Set (Vec d)) = pushMap v.val q t '' P.carrier.extremePoints ℝ := by
  ext y
  rw [Finset.mem_coe, mem_push_generators]
  constructor
  · rintro (rfl | ⟨hy, hne⟩)
    · exact ⟨v.val, v.property, pushMap_chosen _ _ _⟩
    · exact ⟨y, hy, pushMap_other _ _ _ _ hne⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases he : x = v.val
    · exact Or.inl (by simp [pushMap, he])
    · exact Or.inr (by simpa [pushMap, he] using (And.intro hx he))

theorem exposed_push_hull_trace {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (q : Vec d) (t : ℝ) (R : Set (Vec d)) (hRne : R.Nonempty)
    (hR : IsExposed ℝ (push P v q t).carrier R) :
    R = convexHull ℝ (pushMap v.val q t '' oldTrace P v q t R) := by
  calc
    R = convexHull ℝ (((push P v q t).generators : Set (Vec d)) ∩ R) :=
      Geometry.exposed_eq_convexHull_generators (push P v q t) R hRne hR
    _ = _ := by rw [push_generators_eq_image, ← Set.image_inter_preimage]; rfl

/-- Adding a point outside a nonempty affine span raises dimension by one. -/
theorem insert_vectorSpan_rank {d : ℕ} (S : Set (Vec d)) (hS : S.Nonempty)
    (p : Vec d) (hp : p ∉ affineSpan ℝ S) :
    Module.finrank ℝ (vectorSpan ℝ (insert p S)) = Module.finrank ℝ (vectorSpan ℝ S) + 1 := by
  have hle : vectorSpan ℝ S ≤ vectorSpan ℝ (insert p S) := vectorSpan_mono ℝ (Set.subset_insert _ _)
  have hne : vectorSpan ℝ S ≠ vectorSpan ℝ (insert p S) := by
    intro he
    obtain ⟨x, hx⟩ := hS
    have hpx : p - x ∈ vectorSpan ℝ S := he.symm ▸
      (vsub_mem_vectorSpan ℝ (Set.mem_insert p S) (Set.mem_insert_of_mem p hx))
    have hpx' : p - x ∈ (affineSpan ℝ S).direction := by
      rw [direction_affineSpan]
      exact hpx
    exact hp (by simpa using (affineSpan ℝ S).vadd_mem_of_mem_direction hpx' (mem_affineSpan ℝ hx))
  have hlo := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  have hhi := finrank_vectorSpan_insert_le_set ℝ S p
  omega

end Hirsch13.Lift
