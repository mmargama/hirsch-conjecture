import Hirsch13.Polar.Basic
import Hirsch13.Lift.PushFaceRank

noncomputable section

namespace Hirsch13.Polar

/-- A nonzero supporting functional of a hull with zero in its interior has
strictly positive support level. -/
theorem support_level_pos {d : ℕ} (P : Polytope d) (h0 : (0 : Vec d) ∈ interior P.carrier)
    (f : Vec d →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) (hb : ∀ x ∈ P.carrier, f x ≤ c) : 0 < c := by
  obtain ⟨u, hu⟩ := LinearMap.surjective hf (1 : ℝ)
  have hc : ContinuousAt (fun t : ℝ => t • u) 0 := continuousAt_id.smul continuousAt_const
  have he : ∀ᶠ t : ℝ in nhds 0, t • u ∈ P.carrier :=
    hc.eventually (by simpa using mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp he
  have ht : 0 < ε / 2 := by positivity
  have hp : (ε / 2) • u ∈ P.carrier := hh (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith)
  have hb' := hb _ hp
  rw [map_smul, hu, smul_eq_mul, mul_one] at hb'
  exact ht.trans_le hb'

theorem fullDimensional_of_zero_interior {d : ℕ} (P : Polytope d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) : P.FullDimensional :=
  (convex_convexHull ℝ (P.generators : Set (Vec d))).interior_nonempty_iff_affineSpan_eq_top.mp ⟨0, h0⟩

/-- Every primal facet has a polar point whose unit support level recovers
exactly that facet. Its positive normalising denominator is proved. -/
theorem exists_normalised_facet_normal {d : ℕ} (P : Polytope d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) (F : P.Facet) :
    ∃ y ∈ ordinaryPolar P.carrier, y ≠ 0 ∧ F.val = P.carrier ∩ {x | dot x y = 1} := by
  obtain ⟨f, hf, c, hb, he⟩ := Geometry.proper_face_support_nonzero P
    (fullDimensional_of_zero_interior P h0) F.val F.property.2 (by have := F.property.1; omega)
  have hc := support_level_pos P h0 f hf c hb
  let y := c⁻¹ • normalOfLinear f
  have hdot : ∀ x : Vec d, dot x y = f x / c := by
    intro x
    rw [dot_comm]
    change dot (c⁻¹ • normalOfLinear f) x = f x / c
    calc
      _ = c⁻¹ * dot (normalOfLinear f) x := by simp [dot, Finset.mul_sum, mul_assoc]
      _ = _ := by rw [dot_normalOfLinear, div_eq_mul_inv, mul_comm]
  have hy : y ∈ ordinaryPolar P.carrier := by
    intro x hx
    rw [hdot]
    exact (div_le_iff₀ hc).mpr (by simpa using hb x hx)
  have hface : F.val = P.carrier ∩ {x | dot x y = 1} := by
    rw [he]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hdot, div_eq_one_iff_eq hc.ne']
  have hyne : y ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := F.property.2.1
    have hh := (hface ▸ hx).2
    simp [hz, dot] at hh
  exact ⟨y, hy, hyne, hface⟩

/-- On a nonzero support level, linear span has one more dimension than
affine span. -/
theorem span_rank_of_nonzero_level {d : ℕ} (S : Set (Vec d)) (hne : S.Nonempty)
    (f : Vec d →ₗ[ℝ] ℝ) (c : ℝ) (hc : c ≠ 0) (hlevel : ∀ x ∈ S, f x = c) :
    Module.finrank ℝ (Submodule.span ℝ S) = Module.finrank ℝ (vectorSpan ℝ S) + 1 := by
  have hz : (0 : Vec d) ∉ affineSpan ℝ S := by
    intro hh
    have he := Lift.functional_constant_on_affineSpan f S c hlevel hh
    simp only [map_zero] at he
    exact hc he.symm
  have he : affineSpan ℝ (insert (0 : Vec d) S) = (Submodule.span ℝ S).toAffineSubspace := by
    apply SetLike.coe_injective
    exact affineSpan_insert_zero S
  have hh := Lift.insert_vectorSpan_rank S hne 0 hz
  rw [← direction_affineSpan, he] at hh
  rw [Submodule.toAffineSubspace_direction] at hh
  exact hh

/-- The point vectors of a facet at a nonzero support level span the whole
ambient vector space. -/
theorem facet_point_span_top {d : ℕ} (P : Polytope d) (F : P.Facet)
    (f : Vec d →ₗ[ℝ] ℝ) (c : ℝ) (hc : c ≠ 0) (hlevel : ∀ x ∈ F.val, f x = c) :
    Submodule.span ℝ F.val = ⊤ := by
  have hh := span_rank_of_nonzero_level F.val F.property.2.1 f c hc hlevel
  rw [F.property.2.2.2] at hh
  apply Submodule.eq_top_of_finrank_eq
  rw [hh, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hd := F.property.1
  omega

end Hirsch13.Polar
