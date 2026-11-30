import Hirsch13.Geometry.Hyperplanes

noncomputable section
namespace Hirsch13.Geometry

/-- A genuine facet of a full-dimensional five-polytope has a nonzero real
supporting functional. No rationality of the unknown facet is assumed. -/
theorem facet_support (P : Polytope 5) (hP : P.FullDimensional) (F : P.Facet) :
    ∃ f : Vec 5 →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∃ c : ℝ,
      (∀ x ∈ P.carrier, f x ≤ c) ∧ F.val = P.carrier ∩ {x | f x = c} := by
  obtain ⟨p, hp⟩ := F.property.2.1
  obtain ⟨f, hf⟩ := F.property.2.2.1 ⟨p, hp⟩
  have hpm := hp
  rw [hf] at hpm
  have hbound : ∀ x ∈ P.carrier, f x ≤ f p := hpm.2
  have heq : F.val = P.carrier ∩ {x | f x = f p} := by
    rw [hf]
    ext x
    constructor
    · rintro ⟨hx, hm⟩
      exact ⟨hx, le_antisymm (hbound x hx) (hm p hpm.1)⟩
    · rintro ⟨hx, he⟩
      refine ⟨hx, ?_⟩
      intro y hy
      rw [he]
      exact hbound y hy
  refine ⟨f.toLinearMap, ?_, f p, hbound, heq⟩
  intro hz
  have hezero : ∀ x, f x = 0 := fun x => congrArg (fun g : Vec 5 →ₗ[ℝ] ℝ => g x) hz
  have hwhole : F.val = P.carrier := by
    rw [heq]
    ext x
    simp [hezero]
  have hd := F.property.2.2.2
  rw [hwhole, ← direction_affineSpan, hP,
    AffineSubspace.direction_top ℝ (Vec 5) (Vec 5)] at hd
  change Module.finrank ℝ (⊤ : Submodule ℝ (Vec 5)) = 4 at hd
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hd
  norm_num at hd

end Hirsch13.Geometry
