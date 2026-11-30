import Hirsch13.Geometry.VertexHull
import Hirsch13.Geometry.Interior

open scoped Pointwise
noncomputable section
namespace Hirsch13.Geometry

def translateSet {d : ℕ} (c : Vec d) (S : Set (Vec d)) : Set (Vec d) := (fun x => c + x) '' S

@[simp] theorem translateSet_zero {d : ℕ} (S : Set (Vec d)) : translateSet 0 S = S := by
  simp [translateSet]

theorem translateSet_comp {d : ℕ} (c b : Vec d) (S : Set (Vec d)) :
    translateSet c (translateSet b S) = translateSet (c + b) S := by
  simp only [translateSet, Set.image_image]
  congr 1
  funext x
  simp [Function.comp_def, add_assoc]

@[simp] theorem translateSet_neg_cancel {d : ℕ} (c : Vec d) (S : Set (Vec d)) :
    translateSet (-c) (translateSet c S) = S := by rw [translateSet_comp]; simp

theorem translateSet_vectorSpan {d : ℕ} (c : Vec d) (S : Set (Vec d)) :
    vectorSpan ℝ (translateSet c S) = vectorSpan ℝ S := by
  exact vectorSpan_vadd ℝ S c

theorem translateSet_isExposed {d : ℕ} (c : Vec d) (S F : Set (Vec d)) (hF : IsExposed ℝ S F) :
    IsExposed ℝ (translateSet c S) (translateSet c F) := by
  intro hne
  obtain ⟨f, hf⟩ := hF (Set.image_nonempty.mp hne)
  refine ⟨f, ?_⟩
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := hf ▸ hu
    refine ⟨⟨u, hu'.1, rfl⟩, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    simpa only [map_add, add_le_add_iff_left] using hu'.2 z hz
  · rintro ⟨⟨u, hu, rfl⟩, hmax⟩
    refine ⟨u, ?_, rfl⟩
    rw [hf]
    refine ⟨hu, ?_⟩
    intro y hy
    have hh := hmax (c + y) ⟨y, hy, rfl⟩
    simpa only [map_add, add_le_add_iff_left] using hh

theorem translateSet_extreme {d : ℕ} (c : Vec d) (S : Set (Vec d)) (x : Vec d)
    (hx : x ∈ S.extremePoints ℝ) : c + x ∈ (translateSet c S).extremePoints ℝ := by
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro a ⟨u, hu, rfl⟩ b ⟨v, hv, rfl⟩ hseg
  have hs : (fun z : Vec d => c + z) '' openSegment ℝ u v = openSegment ℝ (c + u) (c + v) :=
    image_openSegment ℝ (AffineEquiv.constVAdd ℝ (Vec d) c).toAffineMap u v
  rw [← hs] at hseg
  obtain ⟨z, hz, he⟩ := hseg
  have hzx : z = x := add_left_cancel he
  have heq := hx.2 hu hv (hzx ▸ hz)
  exact congrArg (fun z : Vec d => c + z) heq

theorem translateSet_extremePoints {d : ℕ} (c : Vec d) (S : Set (Vec d)) :
    (translateSet c S).extremePoints ℝ = translateSet c (S.extremePoints ℝ) := by
  ext y
  constructor
  · intro hy
    have hh := translateSet_extreme (-c) (translateSet c S) y hy
    rw [translateSet_neg_cancel] at hh
    exact ⟨-c + y, hh, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact translateSet_extreme c S x hx

def translatePolytope {d : ℕ} (P : Polytope d) (c : Vec d) : Polytope d := by
  classical
  exact ⟨P.generators.image (fun x => c + x)⟩

@[simp] theorem translatePolytope_carrier {d : ℕ} (P : Polytope d) (c : Vec d) :
    (translatePolytope P c).carrier = translateSet c P.carrier := by
  change convexHull ℝ ((P.generators.image (fun x => c + x)) : Set (Vec d)) = _
  rw [Finset.coe_image]
  exact ((AffineEquiv.constVAdd ℝ (Vec d) c).toAffineMap.image_convexHull
    (P.generators : Set (Vec d))).symm

theorem translatePolytope_isFaceDim {d k : ℕ} (P : Polytope d) (c : Vec d) (F : Set (Vec d)) :
    (translatePolytope P c).IsFaceDim k (translateSet c F) ↔ P.IsFaceDim k F := by
  constructor
  · rintro ⟨hne, hex, hrank⟩
    have hh := translateSet_isExposed (-c) (translatePolytope P c).carrier (translateSet c F) hex
    rw [translatePolytope_carrier, translateSet_neg_cancel, translateSet_neg_cancel] at hh
    rw [translateSet_vectorSpan] at hrank
    exact ⟨Set.image_nonempty.mp hne, hh, hrank⟩
  · rintro ⟨hne, hex, hrank⟩
    refine ⟨hne.image _, ?_, ?_⟩
    · rw [translatePolytope_carrier]
      exact translateSet_isExposed c P.carrier F hex
    · rwa [translateSet_vectorSpan]

end Hirsch13.Geometry
