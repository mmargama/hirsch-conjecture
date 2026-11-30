import Hirsch13.Lift.TransverseDirection
import Hirsch13.Lift.GenericPreparation
import Hirsch13.Geometry.Connectivity

noncomputable section
namespace Hirsch13.Lift

/-- The genuine intermediate geometry after suspension: one marked ridge
and one parallel marked facet, covering every actual vertex. -/
structure RidgePrismatoid (d : ℕ) where
  polytope : Polytope d
  fullDimensional : polytope.FullDimensional
  lower : Set (Vec d)
  lower_ridge : polytope.IsRidge lower
  upper : polytope.Facet
  normal : Vec d
  normal_ne : normal ≠ 0
  lo : ℝ
  hi : ℝ
  level_lt : lo < hi
  bounds : ∀ x ∈ polytope.carrier, lo ≤ dot normal x ∧ dot normal x ≤ hi
  lower_eq : lower = polytope.carrier ∩ {x | dot normal x = lo}
  upper_eq : upper.val = polytope.carrier ∩ {x | dot normal x = hi}
  covers : ∀ v : polytope.Vertex, v.val ∈ lower ∪ upper.val

namespace RidgePrismatoid

theorem lower_not_upper {d : ℕ} (R : RidgePrismatoid d) {x : Vec d} (hx : x ∈ R.lower) :
    x ∉ R.upper.val := by
  intro hu
  have hl := (R.lower_eq ▸ hx).2
  have hh := (R.upper_eq ▸ hu).2
  have hlt := R.level_lt
  change dot R.normal x = R.lo at hl
  change dot R.normal x = R.hi at hh
  linarith

theorem lower_neg_eq {d : ℕ} (R : RidgePrismatoid d) :
    R.lower = R.polytope.carrier ∩ {x | (-Geometry.dotLinear R.normal) x = -R.lo} := by
  rw [R.lower_eq]
  ext x
  simp [Geometry.dotLinear]

/-- Every one-vertex displacement within the lower supporting level retains
the original two parallel bounds, whether or not it stays in the old hull. -/
theorem displacement_bounds {d : ℕ} (R : RidgePrismatoid d) (v : R.polytope.Vertex)
    (hv : v.val ∈ R.lower) (q : Vec d) (hq : dot R.normal q = R.lo) (t : ℝ) :
    ∀ x ∈ (push R.polytope v q t).carrier,
      R.lo ≤ dot R.normal x ∧ dot R.normal x ≤ R.hi := by
  let g := Geometry.dotLinear R.normal
  have hgq : g q = g v.val := hq.trans ((R.lower_eq ▸ hv).2).symm
  have hgen : ∀ x ∈ (push R.polytope v q t).generators,
      R.lo ≤ g x ∧ g x ≤ R.hi := by
    intro x hx
    rw [← Finset.mem_coe, push_generators_eq_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [pushMap_preserves_functional _ _ _ g hgq]
    exact R.bounds y hy.1
  intro x hx
  have hlo := Geometry.linear_le_on_convexHull ((push R.polytope v q t).generators : Set (Vec d))
    (-g) (-R.lo) (fun y hy => neg_le_neg (hgen y hy).1) x hx
  have hhi := Geometry.linear_le_on_convexHull ((push R.polytope v q t).generators : Set (Vec d))
    g R.hi (fun y hy => (hgen y hy).2) x hx
  exact ⟨neg_le_neg_iff.mp hlo, hhi⟩

/-- The inward push retains the intermediate marked ridge/facet geometry. -/
def pushed {d : ℕ} (R : RidgePrismatoid d) (v : R.polytope.Vertex)
    (hv : v.val ∈ R.lower) (q : Vec d) (hq : q ∈ R.lower) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hfull : (push R.polytope v q t).FullDimensional)
    (hrem : affineSpan ℝ ((R.polytope.carrier.extremePoints ℝ ∩ R.lower) \ {v.val}) =
      affineSpan ℝ R.lower) : RidgePrismatoid d := by
  let P := push R.polytope v q t
  let X := P.carrier ∩ {x | dot R.normal x = R.lo}
  have hqP : q ∈ R.polytope.carrier := R.lower_ridge.2.2.1.subset hq
  have hvU : v.val ∉ R.upper.val := R.lower_not_upper hv
  have hU := push_preserves_disjoint_face R.polytope v q hqP t ht0 ht1
    R.upper.val R.upper.property.2 hvU
  have hUeq := push_preserves_disjoint_level R.polytope v q hqP t ht0 ht1
    R.upper.val R.upper.property.2 hvU (Geometry.dotLinear R.normal) R.hi R.upper_eq
  have hX : P.IsFaceDim (d - 2) X := by
    have hh := push_preserves_marked_face_dimension R.polytope v q t ht0 ht1.le R.lower
      R.lower_ridge.2 hv hq (-Geometry.dotLinear R.normal) (-R.lo)
      (fun x hx => neg_le_neg (R.bounds x hx).1) R.lower_neg_eq hrem
    simpa [Geometry.dotLinear, X, P] using hh
  refine {
    polytope := P
    fullDimensional := hfull
    lower := X
    lower_ridge := ⟨R.lower_ridge.1, hX⟩
    upper := ⟨R.upper.val, R.upper.property.1, hU⟩
    normal := R.normal
    normal_ne := R.normal_ne
    lo := R.lo
    hi := R.hi
    level_lt := R.level_lt
    bounds := R.displacement_bounds v hv q ((R.lower_eq ▸ hq).2) t
    lower_eq := rfl
    upper_eq := hUeq.symm
    covers := ?_
  }
  exact push_marked_cover R.polytope v q t R.lower R.upper.val hv hq
    (Geometry.dotLinear R.normal) R.lo R.lower_eq R.covers

/-- A transverse displacement creates the lower facet while preserving the
upper facet and parallel-level vertex coverage. Full dimensionality is supplied
by the separately proved small-displacement radius. -/
def resolved {d : ℕ} (R : RidgePrismatoid d) (v : R.polytope.Vertex)
    (hv : v.val ∈ R.lower)
    (hrem : affineSpan ℝ ((R.polytope.carrier.extremePoints ℝ ∩ R.lower) \ {v.val}) =
      affineSpan ℝ R.lower)
    (q : Vec d) (hq : dot R.normal q = R.lo) (hqspan : q ∉ affineSpan ℝ R.lower)
    (t : ℝ) (ht : t ≠ 0) (hfull : (push R.polytope v q t).FullDimensional) : Prismatoid d := by
  let P := push R.polytope v q t
  let X := P.carrier ∩ {x | dot R.normal x = R.lo}
  let g := Geometry.dotLinear R.normal
  have hg : -g ≠ 0 := neg_ne_zero.mpr (Geometry.dotLinear_ne_zero R.normal_ne)
  have hgq : g q = g v.val := hq.trans ((R.lower_eq ▸ hv).2).symm
  have hU := displacement_preserves_disjoint_support_face R.polytope v R.upper.val
    R.upper.property.2 (R.lower_not_upper hv) g R.hi
    (fun x hx => (R.bounds x hx).2) R.upper_eq q hgq t
  have hX : P.IsFacet X := by
    have hh := transverse_marked_level_isFacet R.polytope v R.lower R.lower_ridge hv
      (-g) hg (-R.lo) (fun x hx => neg_le_neg (R.bounds x hx).1) R.lower_neg_eq hrem q
      (by change -dot R.normal q = -R.lo; rw [hq]) hqspan t ht
    simpa [g, Geometry.dotLinear, X, P] using hh
  refine {
    polytope := P
    fullDimensional := hfull
    lower := ⟨X, hX⟩
    upper := ⟨R.upper.val, R.upper.property.1, hU.2⟩
    distinct := ?_
    parallel := ⟨R.normal, R.normal_ne, R.lo, R.hi, R.level_lt,
      R.displacement_bounds v hv q hq t, rfl, hU.1.symm⟩
    covers := ?_
  }
  · intro he
    have hsets : X = R.upper.val := congrArg Subtype.val he
    obtain ⟨x, hx⟩ := hX.2.1
    have hh := (R.upper_eq ▸ (hsets ▸ hx)).2
    have hl := hx.2
    have hlt := R.level_lt
    change dot R.normal x = R.hi at hh
    change dot R.normal x = R.lo at hl
    linarith
  · intro w
    have hw := P.extremePoints_subset_generators w.property
    rw [push_generators_eq_image] at hw
    obtain ⟨y, hy, he⟩ := hw
    have hgval : dot R.normal w.val = dot R.normal y := by
      rw [← he]
      exact pushMap_preserves_functional _ _ _ g hgq y
    rcases R.covers ⟨y, hy⟩ with hL | hH
    · left
      exact ⟨w.property.1, hgval.trans ((R.lower_eq ▸ hL).2)⟩
    · right
      rw [← hU.1]
      exact ⟨w.property.1, hgval.trans ((R.upper_eq ▸ hH).2)⟩

end RidgePrismatoid
end Hirsch13.Lift
