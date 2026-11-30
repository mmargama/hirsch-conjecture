import Hirsch13.Polar.Support
import Hirsch13.Polar.FiniteHull

noncomputable section

namespace Hirsch13.Polar

theorem eq_of_dot_eq_on_spanning {d : ℕ} (S : Set (Vec d))
    (hS : Submodule.span ℝ S = ⊤) (u v : Vec d)
    (h : ∀ x ∈ S, dot x u = dot x v) : u = v := by
  have hk : Submodule.span ℝ S ≤ LinearMap.ker (Geometry.dotLinear (u-v)) := by
    apply Submodule.span_le.mpr
    intro x hx
    change dot (u-v) x = 0
    rw [dot_comm]
    change (Geometry.dotLinear x) (u-v) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (h x hx)
  rw [hS] at hk
  ext i
  have hh := hk (show (Pi.single i 1 : Vec d) ∈ (⊤ : Submodule ℝ (Vec d)) from trivial)
  change dot (u-v) (Pi.single i 1) = 0 at hh
  exact sub_eq_zero.mp (by simpa [dot, Pi.single_apply] using hh)

/-- A unit support point of an actual primal facet is an actual polar vertex. -/
theorem facet_normal_extreme {d : ℕ} (P : Polytope d) (F : P.Facet) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier)
    (hF : F.val = P.carrier ∩ {x | dot x y = 1}) :
    y ∈ (ordinaryPolar P.carrier).extremePoints ℝ := by
  have hs : Submodule.span ℝ F.val = ⊤ :=
    facet_point_span_top P F (Geometry.dotLinear y) 1 one_ne_zero
      (fun x hx => by change dot y x = 1; rw [dot_comm]; exact (hF ▸ hx).2)
  refine ⟨hy, ?_⟩
  intro u hu v hv hseg
  obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
  apply eq_of_dot_eq_on_spanning F.val hs u y
  intro x hx
  have hxp : x ∈ P.carrier := (hF ▸ hx).1
  have hxy : dot x y = 1 := (hF ▸ hx).2
  have hu' := hu x hxp
  have hv' := hv x hxp
  have hh := congrArg (Geometry.dotLinear x) he
  simp only [map_add, map_smul, smul_eq_mul] at hh
  change a * dot x u + b * dot x v = dot x y at hh
  rw [hxy] at hh ⊢
  nlinarith

/-- The actual primal face active at a polar point. -/
def activeFace {d : ℕ} (P : Polytope d) (y : Vec d) : Set (Vec d) :=
  P.carrier ∩ {x | dot x y = 1}

theorem activeFace_eq_convexHull {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier) :
    activeFace P y = convexHull ℝ (activeNormals P y : Set (Vec d)) := by
  have hb : ∀ x ∈ (P.generators : Set (Vec d)), (Geometry.dotLinear y) x ≤ 1 := by
    intro x hx
    change dot y x ≤ 1
    rw [dot_comm]
    exact hy x (subset_convexHull ℝ _ hx)
  have he := Geometry.convexHull_inter_support (P.generators : Set (Vec d))
    (Geometry.dotLinear y) 1 hb
  have hlevels : (fun x : Vec d => (Geometry.dotLinear y) x = 1) =
      (fun x => dot x y = 1) := by funext x; rw [show (Geometry.dotLinear y) x = dot x y by exact dot_comm y x]
  change P.carrier ∩ {x | dot x y = 1} = _
  have hh : (activeNormals P y : Set (Vec d)) =
      (P.generators : Set (Vec d)) ∩ {x | (Geometry.dotLinear y) x = 1} := by
    ext x
    simp only [activeNormals, Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, Set.mem_setOf_eq]
    rw [show (Geometry.dotLinear y) x = dot x y by exact dot_comm y x]
  rw [hh]
  simpa only [hlevels] using he

theorem activeFace_isExposed {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier) : IsExposed ℝ P.carrier (activeFace P y) := by
  have hh := Geometry.support_isExposed (P.generators : Set (Vec d))
    (Geometry.dotLinear y).toContinuousLinearMap 1 (fun x hx => by
      change dot y x ≤ 1
      rw [dot_comm]
      exact hy x (subset_convexHull ℝ _ hx))
  have he : activeFace P y = P.carrier ∩ {x | (Geometry.dotLinear y).toContinuousLinearMap x = 1} := by
    ext x; simp only [activeFace, Set.mem_inter_iff, Set.mem_setOf_eq]
    rw [show (Geometry.dotLinear y).toContinuousLinearMap x = dot x y by exact dot_comm y x]
  rw [he]
  exact hh

/-- Every actual polar vertex determines an actual primal facet. -/
theorem activeFace_isFacet_of_extreme {d : ℕ} (P : Polytope d) (hd : 0 < d) (y : Vec d)
    (hy : y ∈ (ordinaryPolar P.carrier).extremePoints ℝ) : P.IsFacet (activeFace P y) := by
  have hspan := activeNormals_span_top P y hy
  have hne : (activeNormals P y : Set (Vec d)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Submodule.span_empty] at hspan
    have hi := congrArg (fun S : Submodule ℝ (Vec d) => Module.finrank ℝ S) hspan
    simp only [finrank_bot, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hi
    omega
  have hFne : (activeFace P y).Nonempty := by
    rw [activeFace_eq_convexHull P y hy.1]
    exact hne.mono (subset_convexHull ℝ _)
  have hspF : Submodule.span ℝ (activeFace P y) = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_mono
    intro x hx
    exact ⟨subset_convexHull ℝ _ (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hr := span_rank_of_nonzero_level (activeFace P y) hFne
    (Geometry.dotLinear y) 1 one_ne_zero (fun x hx => by change dot y x = 1; rw [dot_comm]; exact hx.2)
  rw [hspF, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  exact ⟨hd, hFne, activeFace_isExposed P y hy.1, by omega⟩

end Hirsch13.Polar
