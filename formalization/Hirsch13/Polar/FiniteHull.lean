import Hirsch13.Polar.Basic

noncomputable section
namespace Hirsch13.Polar

/-- All active stored primal normals, including any redundant ones. -/
def activeNormals {d : ℕ} (P : Polytope d) (y : Vec d) : Finset (Vec d) := by
  classical
  exact P.generators.filter (fun x => dot x y = 1)

/-- If the active normals did not span the whole space, a sufficiently short
nontrivial segment through the point would remain in the ordinary polar. -/
theorem activeNormals_span_top {d : ℕ} (P : Polytope d) (y : Vec d)
    (hy : y ∈ (ordinaryPolar P.carrier).extremePoints ℝ) :
    Submodule.span ℝ (activeNormals P y : Set (Vec d)) = ⊤ := by
  classical
  by_contra hne
  have hlt : Submodule.span ℝ (activeNormals P y : Set (Vec d)) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨u, hu, hunot⟩ := SetLike.exists_of_lt hlt
  obtain ⟨f, hfu, hker⟩ := Submodule.exists_le_ker_of_notMem hunot
  let z := normalOfLinear f
  have hz : z ≠ 0 := by
    intro he
    apply hfu
    rw [← dot_normalOfLinear f u]
    change dot z u = 0
    rw [he]
    simp [dot]
  have hactive : ∀ x ∈ activeNormals P y, dot x z = 0 := by
    intro x hx
    have hh := hker (Submodule.subset_span hx)
    change f x = 0 at hh
    rw [dot_comm, dot_normalOfLinear]
    exact hh
  let I := {x : {x : Vec d // x ∈ P.generators} // dot x.val y ≠ 1}
  let gap : I → ℝ → ℝ := fun i t => 1 - (Geometry.dotLinear i.val.val) (y + t • z)
  have hgap : ∀ i, ContinuousAt (gap i) 0 := by
    intro i
    exact continuousAt_const.sub ((Geometry.dotLinear i.val.val).toContinuousLinearMap.continuous.continuousAt.comp
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))
  have hgap0 : ∀ i, 0 < gap i 0 := by
    intro i
    have hh := (mem_ordinaryPolar_iff_generators P y).mp hy.1 i.val.val i.val.property
    have hlt : dot i.val.val y < 1 := lt_of_le_of_ne hh i.property
    simpa [gap, Geometry.dotLinear] using sub_pos.mpr hlt
  obtain ⟨ε, hε, hcontrol⟩ := Lift.finite_strict_nonzero_radius gap
    (fun _ : Fin 0 => fun _ => (0 : ℝ)) hgap (by intro i; exact Fin.elim0 i)
    hgap0 (by intro i; exact Fin.elim0 i)
  have hline : ∀ t : ℝ, |t| < ε → y + t • z ∈ ordinaryPolar P.carrier := by
    intro t ht
    apply (mem_ordinaryPolar_iff_generators P _).mpr
    intro x hx
    by_cases hxy : dot x y = 1
    · have hxact : x ∈ activeNormals P y := by simp [activeNormals, hx, hxy]
      have hxz := hactive x hxact
      change (Geometry.dotLinear x) (y + t • z) ≤ 1
      simp only [map_add, map_smul, smul_eq_mul]
      change dot x y + t * dot x z ≤ 1
      rw [hxy, hxz]
      simp
    · have hh := (hcontrol t ht).1 (⟨⟨x, hx⟩, hxy⟩ : I)
      change 0 < 1 - dot x (y + t • z) at hh
      linarith
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : |t| < ε := by rw [abs_of_pos ht]; dsimp [t]; linarith
  have hmε : |-t| < ε := by simpa using htε
  have hseg : y ∈ openSegment ℝ (y + t • z) (y + (-t) • z) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have he := hy.2 (hline t htε) (hline (-t) hmε) hseg
  have hzero : t • z = 0 := add_left_cancel (he.trans (add_zero y).symm)
  exact hz ((smul_eq_zero.mp hzero).resolve_left ht.ne')

/-- Active index sets identify extreme points, so there are finitely many of
them. This covers arbitrary finite halfspace descriptions of this polar. -/
theorem finite_extremePoints_ordinaryPolar {d : ℕ} (P : Polytope d) :
    ((ordinaryPolar P.carrier).extremePoints ℝ).Finite := by
  classical
  let V := {y : Vec d // y ∈ (ordinaryPolar P.carrier).extremePoints ℝ}
  let I := {s : Finset (Vec d) // s ∈ P.generators.powerset}
  let code : V → I := fun y => ⟨activeNormals P y.val,
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hinj : Function.Injective code := by
    intro y z he
    have hc : activeNormals P y.val = activeNormals P z.val := congrArg Subtype.val he
    let g := Geometry.dotLinear (y.val - z.val)
    have hle : Submodule.span ℝ (activeNormals P y.val : Set (Vec d)) ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      intro x hx
      have hyx : dot x y.val = 1 := (Finset.mem_filter.mp hx).2
      have hzmem : x ∈ activeNormals P z.val := hc ▸ hx
      have hzx : dot x z.val = 1 := (Finset.mem_filter.mp hzmem).2
      change dot (y.val - z.val) x = 0
      rw [dot_comm]
      change (Geometry.dotLinear x) (y.val - z.val) = 0
      rw [map_sub]
      change dot x y.val - dot x z.val = 0
      rw [hyx, hzx, sub_self]
    rw [activeNormals_span_top P y.val y.property] at hle
    apply Subtype.ext
    ext i
    have hh := hle (show (Pi.single i 1 : Vec d) ∈ (⊤ : Submodule ℝ (Vec d)) from trivial)
    change dot (y.val - z.val) (Pi.single i 1) = 0 at hh
    have heq : y.val i - z.val i = 0 := by simpa [dot, Pi.single_apply] using hh
    exact sub_eq_zero.mp heq
  letI : Fintype V := Fintype.ofInjective code hinj
  exact Set.toFinite _

/-- Finite-hull realisation of the ordinary polar, with the interior hypothesis
explicit in its interface. -/
def ordinaryPolarPolytope {d : ℕ} (P : Polytope d)
    (_h0 : (0 : Vec d) ∈ interior P.carrier) : Polytope d :=
  ⟨(finite_extremePoints_ordinaryPolar P).toFinset⟩

theorem ordinaryPolarPolytope_carrier {d : ℕ} (P : Polytope d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) :
    (ordinaryPolarPolytope P h0).carrier = ordinaryPolar P.carrier := by
  change convexHull ℝ ((finite_extremePoints_ordinaryPolar P).toFinset : Set (Vec d)) = _
  rw [Set.Finite.coe_toFinset]
  have hclosed := (finite_extremePoints_ordinaryPolar P).isCompact_convexHull.isClosed
  simpa only [hclosed.closure_eq] using
    closure_convexHull_extremePoints (ordinaryPolar_isCompact P h0) (ordinaryPolar_convex P.carrier)

theorem ordinaryPolarPolytope_fullDimensional {d : ℕ} (P : Polytope d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) : (ordinaryPolarPolytope P h0).FullDimensional := by
  apply (convex_convexHull ℝ ((ordinaryPolarPolytope P h0).generators : Set (Vec d))).interior_nonempty_iff_affineSpan_eq_top.mp
  rw [show convexHull ℝ ((ordinaryPolarPolytope P h0).generators : Set (Vec d)) =
    ordinaryPolar P.carrier from ordinaryPolarPolytope_carrier P h0]
  exact ⟨0, zero_mem_interior_ordinaryPolar P⟩

end Hirsch13.Polar
