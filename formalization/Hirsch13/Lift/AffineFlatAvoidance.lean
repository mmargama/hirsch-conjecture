import Hirsch13.Lift.PushMarked
import Hirsch13.Lift.PerturbationAvoidance

namespace Hirsch13.Lift

/-- The nonzero points of a line leaving an affine flat stay outside it. -/
theorem pushPoint_mem_flat_iff {d : ℕ} (S : AffineSubspace ℝ (Vec d))
    (p q : Vec d) (hp : p ∈ S) (t : ℝ) (ht : t ≠ 0) :
    pushPoint p q t ∈ S ↔ q ∈ S := by
  rw [pushPoint, ← AffineMap.lineMap_apply_module]
  constructor
  · intro hh
    have hi := AffineMap.lineMap_mem t⁻¹ hp hh
    simpa only [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht,
      AffineMap.lineMap_apply_one] using hi
  · exact AffineMap.lineMap_mem t hp

/-- Relative neighbourhood avoidance for arbitrary finite affine flats. -/
theorem exists_mem_convex_neighbourhood_avoiding_flats {d : ℕ} {ι : Type*} [Finite ι]
    (K U : Set (Vec d)) (hK : Convex ℝ K) (hU : IsOpen U) (hne : (K ∩ U).Nonempty)
    (S : ι → AffineSubspace ℝ (Vec d))
    (hproper : ∀ i, ∃ x ∈ K, x ∉ S i) :
    ∃ x ∈ K ∩ U, ∀ i, x ∉ S i := by
  classical
  letI := Fintype.ofFinite ι
  have hfin : ∀ t : Finset ι, ∃ x ∈ K ∩ U, ∀ i ∈ t, x ∉ S i := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hne
    | @insert i t hit ih =>
      obtain ⟨p, hp, hpavoid⟩ := ih
      by_cases hpi : p ∈ S i
      · obtain ⟨q, hq, hqavoid⟩ := hproper i
        let W : Set (Vec d) := U ∩ {x | ∀ j ∈ t, x ∉ S j}
        have hW : IsOpen W := by
          apply hU.inter
          convert (isOpen_biInter_finset (s := t) (f := fun j => {x | x ∉ S j})
            (fun j _ => ((S j).isClosed_direction_iff.mp
              (S j).direction.closed_of_finiteDimensional).isOpen_compl)) using 1
          ext x
          simp
        let path : ℝ → Vec d := fun a => (1 - a) • p + a • q
        have hpath : Continuous path :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hpre : IsOpen (path ⁻¹' W) := hW.preimage hpath
        have hzero : (0 : ℝ) ∈ path ⁻¹' W := by simpa [path, W] using ⟨hp.2, hpavoid⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
        let a : ℝ := min ε 1 / 2
        have ha : 0 < a := by dsimp [a]; positivity
        have haε : a < ε := by dsimp [a]; have := min_le_left ε 1; linarith
        have ha1 : a < 1 := by dsimp [a]; have := min_le_right ε 1; linarith
        have hpa : path a ∈ W := hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha]
          exact haε)
        refine ⟨path a, ⟨hK hp.1 hq (by linarith) ha.le (by ring), hpa.1⟩, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · intro he
          exact hqavoid ((pushPoint_mem_flat_iff (S j) p q hpi a ha.ne').mp he)
        · exact hpa.2 j hj
      · exact ⟨p, hp, fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hpi
          · exact hpavoid j hj⟩
  simpa using hfin Finset.univ


end Hirsch13.Lift
