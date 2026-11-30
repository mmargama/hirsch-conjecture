import Hirsch13.Lift.Perturbation

namespace Hirsch13.Lift

/-- A nonempty relatively open neighbourhood in a convex set contains a point
outside any finite family of affine hyperplanes proper on that set. The open
set is ambient; intersecting it with `K` expresses relative openness. -/
theorem exists_mem_convex_neighbourhood_avoiding {d : ℕ} {ι : Type*} [Finite ι]
    (K U : Set (Vec d)) (hK : Convex ℝ K) (hU : IsOpen U) (hne : (K ∩ U).Nonempty)
    (f : ι → Vec d →L[ℝ] ℝ) (c : ι → ℝ)
    (hproper : ∀ i, ∃ x ∈ K, f i x ≠ c i) :
    ∃ x ∈ K ∩ U, ∀ i, f i x ≠ c i := by
  classical
  letI := Fintype.ofFinite ι
  have hfin : ∀ t : Finset ι, ∃ x ∈ K ∩ U, ∀ i ∈ t, f i x ≠ c i := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hne
    | @insert i t hit ih =>
      obtain ⟨p, hp, hpavoid⟩ := ih
      by_cases hpi : f i p = c i
      · obtain ⟨q, hq, hqavoid⟩ := hproper i
        let W : Set (Vec d) := U ∩ {x | ∀ j ∈ t, f j x ≠ c j}
        have hW : IsOpen W := by
          apply hU.inter
          convert (isOpen_biInter_finset (s := t) (f := fun j => {x | f j x ≠ c j})
            (fun j _ => isOpen_ne.preimage (f j).continuous)) using 1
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
          have he' : (1 - a) * f j p + a * f j q = c j := by
            simpa only [path, map_add, map_smul, smul_eq_mul] using he
          have hz : a * (f j q - c j) = 0 := by rw [hpi] at he'; nlinarith
          exact hqavoid (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha.ne'))
        · exact hpa.2 j hj
      · exact ⟨p, hp, fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hpi
          · exact hpavoid j hj⟩
  simpa using hfin Finset.univ

/-- Specialisation to a genuine facet, with no full-dimensionality assumption
on the facet as a subset of the ambient space. -/
theorem exists_generic_point_in_facet_neighbourhood {d : ℕ} {ι : Type*} [Finite ι]
    (P : Polytope d) (F : P.Facet) (U : Set (Vec d)) (hU : IsOpen U)
    (hne : (F.val ∩ U).Nonempty) (f : ι → Vec d →L[ℝ] ℝ) (c : ι → ℝ)
    (hproper : ∀ i, ∃ x ∈ F.val, f i x ≠ c i) :
    ∃ x ∈ F.val ∩ U, ∀ i, f i x ≠ c i :=
  exists_mem_convex_neighbourhood_avoiding F.val U
    (F.property.2.2.1.convex (convex_convexHull ℝ _)) hU hne f c hproper

end Hirsch13.Lift
