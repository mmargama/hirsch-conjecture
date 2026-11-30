import Hirsch13.Geometry.Definitions
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace Hirsch13.Geometry

theorem dense_compl_proper_subspace {d : ℕ} (S : Submodule ℝ (Vec d)) (hS : S ≠ ⊤) :
    Dense (S : Set (Vec d))ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hn
  exact hS (S.eq_top_of_nonempty_interior' hn)

theorem dense_avoid_finite_subspaces {d : ℕ} {ι : Type*} [Finite ι]
    (S : ι → Submodule ℝ (Vec d)) (hS : ∀ i, S i ≠ ⊤) :
    Dense {x | ∀ i, x ∉ S i} := by
  classical
  letI := Fintype.ofFinite ι
  have hfin : ∀ t : Finset ι, Dense {x | ∀ i ∈ t, x ∉ S i} := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (dense_univ : Dense (Set.univ : Set (Vec d)))
    | @insert i t hi ih =>
      have hh := (dense_compl_proper_subspace (S i) (hS i)).inter_of_isOpen_left ih
        (S i).closed_of_finiteDimensional.isOpen_compl
      simpa only [Finset.mem_insert, forall_eq_or_imp, Set.setOf_and] using hh
  simpa using hfin Finset.univ

theorem sup_singleton_ne_top_of_codim_two {d : ℕ} (S : Submodule ℝ (Vec d))
    (hS : Module.finrank ℝ S + 2 ≤ d) (x : Vec d) :
    S ⊔ Submodule.span ℝ {x} ≠ ⊤ := by
  have hle := Submodule.finrank_add_le_finrank_add_finrank S (Submodule.span ℝ {x})
  have hline : Module.finrank ℝ (Submodule.span ℝ {x}) ≤ 1 := by
    simpa using (finrank_span_le_card ({x} : Set (Vec d)))
  intro he
  rw [he, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  omega

theorem segment_avoids_subspace {d : ℕ} (S : Submodule ℝ (Vec d)) (x z : Vec d)
    (hx : x ∉ S) (hz : z ∉ S ⊔ Submodule.span ℝ {x}) :
    ∀ y ∈ segment ℝ x z, y ∉ S := by
  rintro y ⟨a, b, ha, hb, hab, rfl⟩ hy
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    exact hx (by simpa [hb0, ha1] using hy)
  · apply hz
    apply ((S ⊔ Submodule.span ℝ {x}).smul_mem_iff hb0).mp
    have hya : a • x ∈ S ⊔ Submodule.span ℝ {x} :=
      (S ⊔ Submodule.span ℝ {x}).smul_mem a
        ((show Submodule.span ℝ {x} ≤ S ⊔ Submodule.span ℝ {x} from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton x)))
    have hyy : a • x + b • z ∈ S ⊔ Submodule.span ℝ {x} :=
      (show S ≤ S ⊔ Submodule.span ℝ {x} from le_sup_left) hy
    simpa only [add_sub_cancel_left] using (S ⊔ Submodule.span ℝ {x}).sub_mem hyy hya

/-- A broken line joins any two points outside finitely many linear subspaces
of codimension at least two. No general-position premise is assumed. -/
theorem exists_preconnected_avoiding_subspaces {d : ℕ} {ι : Type*} [Finite ι]
    (S : ι → Submodule ℝ (Vec d)) (hS : ∀ i, Module.finrank ℝ (S i) + 2 ≤ d)
    (x y : Vec d) (hx : ∀ i, x ∉ S i) (hy : ∀ i, y ∉ S i) :
    ∃ s : Set (Vec d), IsPreconnected s ∧ x ∈ s ∧ y ∈ s ∧
      ∀ z ∈ s, ∀ i, z ∉ S i := by
  let T : ι ⊕ ι → Submodule ℝ (Vec d) := Sum.elim
    (fun i => S i ⊔ Submodule.span ℝ {x})
    (fun i => S i ⊔ Submodule.span ℝ {y})
  have hT : ∀ i, T i ≠ ⊤ := by
    intro i
    cases i with
    | inl i => exact sup_singleton_ne_top_of_codim_two (S i) (hS i) x
    | inr i => exact sup_singleton_ne_top_of_codim_two (S i) (hS i) y
  obtain ⟨z, hz⟩ := (dense_avoid_finite_subspaces T hT).nonempty
  refine ⟨segment ℝ x z ∪ segment ℝ y z,
    IsPreconnected.union z (right_mem_segment ℝ x z) (right_mem_segment ℝ y z)
      (convex_segment x z).isPreconnected (convex_segment y z).isPreconnected,
    Or.inl (left_mem_segment ℝ x z), Or.inr (left_mem_segment ℝ y z), ?_⟩
  intro p hp i
  rcases hp with hp | hp
  · exact segment_avoids_subspace (S i) x z (hx i) (hz (Sum.inl i)) p hp
  · exact segment_avoids_subspace (S i) y z (hy i) (hz (Sum.inr i)) p hp

/-- A nonempty convex set avoids finitely many linear subspaces whenever it
is not contained in any one of them. The small displacement is justified by
openness of the already satisfied finite list of exclusions. -/
theorem exists_mem_convex_avoiding_subspaces {d : ℕ} {ι : Type*} [Finite ι]
    (K : Set (Vec d)) (hK : Convex ℝ K) (hne : K.Nonempty)
    (S : ι → Submodule ℝ (Vec d)) (hS : ∀ i, ∃ x ∈ K, x ∉ S i) :
    ∃ x ∈ K, ∀ i, x ∉ S i := by
  classical
  letI := Fintype.ofFinite ι
  have hfin : ∀ t : Finset ι, ∃ x ∈ K, ∀ i ∈ t, x ∉ S i := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hne
    | @insert i t hit ih =>
      obtain ⟨p, hp, hpavoid⟩ := ih
      by_cases hpi : p ∈ S i
      · obtain ⟨q, hq, hqavoid⟩ := hS i
        let U : Set (Vec d) := {x | ∀ j ∈ t, x ∉ S j}
        have hU : IsOpen U := by
          convert (isOpen_biInter_finset (s := t) (f := fun j => (S j : Set (Vec d))ᶜ)
            (fun j _ => (S j).closed_of_finiteDimensional.isOpen_compl)) using 1
          ext x
          simp [U]
        let f : ℝ → Vec d := fun a => (1 - a) • p + a • q
        have hf : Continuous f :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hpre : IsOpen (f ⁻¹' U) := hU.preimage hf
        have hzero : (0 : ℝ) ∈ f ⁻¹' U := by simpa [f, U] using hpavoid
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
        let a : ℝ := min ε 1 / 2
        have ha : 0 < a := by dsimp [a]; positivity
        have haε : a < ε := by dsimp [a]; have := min_le_left ε 1; linarith
        have ha1 : a < 1 := by dsimp [a]; have := min_le_right ε 1; linarith
        have hfa : f a ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha]
          exact haε)
        refine ⟨f a, hK hp hq (by linarith) ha.le (by ring), ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · intro hfi
          apply hqavoid
          apply ((S j).smul_mem_iff ha.ne').mp
          have hh := (S j).sub_mem hfi ((S j).smul_mem (1 - a) hpi)
          simpa only [f, add_sub_cancel_left] using hh
        · exact hfa j hj
      · exact ⟨p, hp, fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hpi
          · exact hpavoid j hj⟩
  simpa using hfin Finset.univ

end Hirsch13.Geometry
