import Hirsch13.Lift.SuspensionSupports
import Hirsch13.Lift.SuspensionVertices

namespace Hirsch13.Lift

/-- Distinct parallel supporting levels make the marked bases disjoint. -/
theorem prismatoid_upper_not_lower {d : ℕ} (Q : Prismatoid d) {x : Vec d}
    (hx : x ∈ Q.upper.val) : x ∉ Q.lower.val := by
  obtain ⟨a, ha, l, h, hlh, hb, hlo, hup⟩ := Q.parallel
  intro hxl
  have hu : dot a x = h := (hup ▸ hx).2
  have hl : dot a x = l := (hlo ▸ hxl).2
  linarith

theorem prismatoid_suspension_opposite_base {d : ℕ} (Q : Prismatoid d)
    (v : Q.polytope.Vertex) (hv : v.val ∈ Q.upper.val) :
    (suspension Q.polytope v).IsRidge (embed '' Q.lower.val) ∧
    ¬(suspension Q.polytope v).IsFacet (embed '' Q.lower.val) :=
  ⟨embedded_facet_isRidge Q.polytope Q.fullDimensional v Q.lower
    (prismatoid_upper_not_lower Q hv),
    embedded_facet_not_isFacet Q.polytope v Q.lower⟩

theorem prismatoid_suspension_covers {d : ℕ} (Q : Prismatoid d)
    (v : Q.polytope.Vertex) (hv : v.val ∈ Q.upper.val)
    (w : (suspension Q.polytope v).Vertex) :
    w.val ∈ (embed '' Q.lower.val) ∪
      (facetOver Q.polytope Q.fullDimensional v Q.upper 1 (Or.inl rfl)).val := by
  have hw := (Set.ext_iff.mp (suspension_extremePoints Q.polytope v) w.val).mp w.property
  rcases hw with hw | ⟨x, hx, he⟩
  · rcases Set.mem_insert_iff.mp hw with hu | hl
    · rw [hu]
      exact Or.inr (facetOver_apex Q.polytope Q.fullDimensional v Q.upper 1 _)
    · have hl := Set.mem_singleton_iff.mp hl
      rw [hl]
      exact Or.inr ((facetOver_other_apex_iff Q.polytope Q.fullDimensional v Q.upper 1 _).mpr hv)
  · rw [← he]
    rcases Q.covers ⟨x, hx.1⟩ with hlo | hup
    · exact Or.inl ⟨x, hlo, rfl⟩
    · exact Or.inr ((facetOver_section Q.polytope Q.fullDimensional v Q.upper 1 _ x).mpr hup)

@[simp] theorem dot_embed_left {d : ℕ} (a : Vec d) (y : Vec (d + 1)) :
    dot (embed a) y = dot a (project y) := by
  simp [dot, Fin.sum_univ_succ, embed, project]

/-- Both marked supporting levels survive. The lower level is a ridge at this
stage, so this theorem deliberately does not construct a Prismatoid. -/
theorem prismatoid_suspension_parallel {d : ℕ} (Q : Prismatoid d)
    (v : Q.polytope.Vertex) (hv : v.val ∈ Q.upper.val) :
    ∃ a : Vec (d + 1), a ≠ 0 ∧ ∃ l h : ℝ, l < h ∧
      (∀ y ∈ (suspension Q.polytope v).carrier, l ≤ dot a y ∧ dot a y ≤ h) ∧
      embed '' Q.lower.val = (suspension Q.polytope v).carrier ∩ {y | dot a y = l} ∧
      (facetOver Q.polytope Q.fullDimensional v Q.upper 1 (Or.inl rfl)).val =
        (suspension Q.polytope v).carrier ∩ {y | dot a y = h} := by
  obtain ⟨a, ha, l, h, hlh, hb, hlo, hup⟩ := Q.parallel
  have hne : embed a ≠ 0 := by
    intro he
    apply ha
    simpa using congrArg project he
  refine ⟨embed a, hne, l, h, hlh, ?_, ?_, ?_⟩
  · intro y hy
    simp only [dot_embed_left]
    exact hb _ (project_mem_original Q.polytope v hy)
  · simp only [dot_embed_left]
    have hvc : dot a v.val = h := (hup ▸ hv).2
    have hloweq : Q.lower.val = Q.polytope.carrier ∩ {x | (-Geometry.dotLinear a) x = -l} := by
      rw [hlo]
      ext x
      simp [Geometry.dotLinear]
    have hh := projected_support_missing Q.polytope v Q.lower (-Geometry.dotLinear a) (-l)
      (by intro x hx; change -dot a x ≤ -l; linarith [(hb x hx).1]) hloweq
      (by change -dot a v.val < -l; linarith)
    simpa [Geometry.dotLinear] using hh.symm
  · simp only [dot_embed_left]
    have hh := projected_support_containing Q.polytope Q.fullDimensional v Q.upper
      (Geometry.dotLinear a) h (fun x hx => (hb x hx).2) hup hv
    simpa [Geometry.dotLinear] using hh.symm

end Hirsch13.Lift
