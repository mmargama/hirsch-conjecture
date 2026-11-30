import Hirsch13.Geometry.SupportingFaces

noncomputable section
namespace Hirsch13.Geometry

/-- For an exposed hull of independent points, nonempty face dimension is
exactly one less than the number of points. The empty family is excluded by
the nonemptiness field, including when `k = 0`. -/
theorem faceDim_iff_card_of_affineIndependent {d k : ℕ} {α : Type*} [Fintype α]
    (P : Polytope d) (F : Set (Vec d)) (q : α → Vec d)
    (hq : AffineIndependent ℝ q) (hF : IsExposed ℝ P.carrier F)
    (heq : F = convexHull ℝ (Set.range q)) :
    P.IsFaceDim k F ↔ Fintype.card α = k + 1 := by
  have hspan : vectorSpan ℝ F = vectorSpan ℝ (Set.range q) := by
    rw [heq, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  constructor
  · intro h
    have hne := h.1
    rw [heq, convexHull_nonempty_iff] at hne
    obtain ⟨x, i, hi⟩ := hne
    letI : Nonempty α := ⟨i⟩
    have hc := hq.finrank_vectorSpan_add_one
    rw [← hspan, h.2.2] at hc
    exact hc.symm
  · intro hc
    have hpos : 0 < Fintype.card α := by omega
    letI : Nonempty α := Fintype.card_pos_iff.mp hpos
    let i : α := Classical.choice inferInstance
    refine ⟨?_, hF, ?_⟩
    · rw [heq, convexHull_nonempty_iff]
      exact ⟨q i, ⟨i, rfl⟩⟩
    · rw [hspan]
      exact hq.finrank_vectorSpan hc

end Hirsch13.Geometry
