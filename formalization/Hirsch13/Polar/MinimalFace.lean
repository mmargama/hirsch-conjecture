import Hirsch13.Polar.ActiveRank
import Hirsch13.Polar.Facets
noncomputable section

namespace Hirsch13.Polar

/-- The face where all constraints active at `y` remain active. -/
def minimalPolarFace {d : ℕ} (P : Polytope d) (y : Vec d) : Set (Vec d) :=
  ordinaryPolar P.carrier ∩ {z | ∀ x ∈ activeNormals P y, dot x z = 1}

theorem self_mem_minimalPolarFace {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier) : y ∈ minimalPolarFace P y :=
  ⟨hy, fun _ hx => (Finset.mem_filter.mp hx).2⟩

/-- Every direction annihilating the active constraints admits a two-sided
short segment in the same polar face. -/
theorem activeKernel_segment {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier) (z : Vec d) (hz : z ∈ activeKernel P y) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → y + t • z ∈ minimalPolarFace P y := by
  classical
  have hactive := (mem_activeKernel P y z).mp hz
  let I := {x : {x : Vec d // x ∈ P.generators} // dot x.val y ≠ 1}
  let gap : I → ℝ → ℝ := fun i t => 1 - (Geometry.dotLinear i.val.val) (y + t • z)
  have hgap : ∀ i, ContinuousAt (gap i) 0 := by
    intro i
    exact continuousAt_const.sub ((Geometry.dotLinear i.val.val).toContinuousLinearMap.continuous.continuousAt.comp
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))
  have hgap0 : ∀ i, 0 < gap i 0 := by
    intro i
    have hh := (mem_ordinaryPolar_iff_generators P y).mp hy i.val.val i.val.property
    have hlt : dot i.val.val y < 1 := lt_of_le_of_ne hh i.property
    simpa [gap, Geometry.dotLinear] using sub_pos.mpr hlt
  obtain ⟨ε, hε, hcontrol⟩ := Lift.finite_strict_nonzero_radius gap
    (fun _ : Fin 0 => fun _ => (0 : ℝ)) hgap (by intro i; exact Fin.elim0 i)
    hgap0 (by intro i; exact Fin.elim0 i)
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have hlevel : ∀ x ∈ activeNormals P y, dot x (y + t • z) = 1 := by
    intro x hx
    change (Geometry.dotLinear x) (y + t • z) = 1
    simp only [map_add, map_smul, smul_eq_mul]
    change dot x y + t * dot x z = 1
    rw [(Finset.mem_filter.mp hx).2, hactive x hx]
    ring
  refine ⟨(mem_ordinaryPolar_iff_generators P _).mpr ?_, hlevel⟩
  intro x hx
  by_cases hxy : dot x y = 1
  · exact (hlevel x (by simp [activeNormals, hx, hxy])).le
  · have hh := (hcontrol t ht).1 (⟨⟨x, hx⟩, hxy⟩ : I)
    change 0 < 1 - dot x (y + t • z) at hh
    linarith

theorem minimalPolarFace_vectorSpan {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier) :
    vectorSpan ℝ (minimalPolarFace P y) = activeKernel P y := by
  have hym := self_mem_minimalPolarFace P y hy
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hym]
    apply Submodule.span_le.mpr
    rintro z ⟨u, hu, rfl⟩
    apply (mem_activeKernel P y _).mpr
    intro x hx
    change (Geometry.dotLinear x) (u-y) = 0
    rw [map_sub]
    change dot x u - dot x y = 0
    rw [hu.2 x hx, hym.2 x hx, sub_self]
  · intro z hz
    obtain ⟨ε,hε,hh⟩ := activeKernel_segment P y hy z hz
    have ht : 0 < ε/2 := by positivity
    have hp := hh (ε/2) (by rw [abs_of_pos ht]; linarith)
    have hs : (ε/2) • z ∈ vectorSpan ℝ (minimalPolarFace P y) := by
      have hh' := vsub_mem_vectorSpan ℝ hp hym
      simpa only [vsub_eq_sub, add_sub_cancel_left] using hh'
    have hh' := (vectorSpan ℝ (minimalPolarFace P y)).smul_mem (ε/2)⁻¹ hs
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hh'

theorem minimalPolarFace_isExposed {d : ℕ} (P : Polytope d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) (y : Vec d) :
    IsExposed ℝ (ordinaryPolarPolytope P h0).carrier (minimalPolarFace P y) := by
  classical
  let Q := ordinaryPolarPolytope P h0
  have hfinite : ∀ t : Finset (Vec d), t ⊆ P.generators →
      IsExposed ℝ Q.carrier (Q.carrier ∩ {z | ∀ x ∈ t, dot x z = 1}) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro ht; simpa using IsExposed.refl Q.carrier
    | @insert x t hxt ih =>
      intro ht
      have hxP : x ∈ P.carrier := subset_convexHull ℝ _ (ht (Finset.mem_insert_self _ _))
      have hx : x ∈ ordinaryPolar Q.carrier := by
        intro z hz
        rw [dot_comm]
        have hz' : z ∈ ordinaryPolar P.carrier := (ordinaryPolarPolytope_carrier P h0) ▸ hz
        exact hz' x hxP
      have hex := activeFace_isExposed Q x hx
      have ht' := ih (fun z hz => ht (Finset.mem_insert_of_mem hz))
      have he : Q.carrier ∩ {z | ∀ a ∈ insert x t, dot a z = 1} =
          activeFace Q x ∩ (Q.carrier ∩ {z | ∀ a ∈ t, dot a z = 1}) := by
        ext z
        simp only [activeFace, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.forall_mem_insert]
        rw [dot_comm z x]
        tauto
      rw [he]
      exact hex.inter ht'
  have hh := hfinite (activeNormals P y) (Finset.filter_subset _ _)
  simpa only [Q, ordinaryPolarPolytope_carrier, minimalPolarFace] using hh

/-- The active face is contained in every exposed polar face through `y`. -/
theorem minimalPolarFace_subset_exposed {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ ordinaryPolar P.carrier) (E : Set (Vec d))
    (hE : IsExposed ℝ (ordinaryPolar P.carrier) E) (hyE : y ∈ E) :
    minimalPolarFace P y ⊆ E := by
  intro z hz
  have hk : y-z ∈ activeKernel P y := by
    apply (mem_activeKernel P y _).mpr
    intro x hx
    change (Geometry.dotLinear x) (y-z) = 0
    rw [map_sub]
    change dot x y - dot x z = 0
    rw [(Finset.mem_filter.mp hx).2, hz.2 x hx, sub_self]
  obtain ⟨ε,hε,hh⟩ := activeKernel_segment P y hy (y-z) hk
  let t := ε/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hw := hh t (by rw [abs_of_pos ht]; dsimp [t]; linarith)
  apply hE.isExtreme.left_mem_of_mem_openSegment hz.1 hw.1 hyE
  refine ⟨t/(1+t), 1/(1+t), by positivity, by positivity, ?_, ?_⟩
  · field_simp; ring
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    <;> ring

end Hirsch13.Polar
