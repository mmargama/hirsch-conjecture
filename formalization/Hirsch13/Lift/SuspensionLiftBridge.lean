import Hirsch13.Lift.SuspensionMarked
import Hirsch13.Lift.BaseSelection

namespace Hirsch13.Lift

/-- Every nonempty exposed face of a finite hull contains an actual vertex. -/
theorem exists_vertex_in_face {d k : ℕ} (P : Polytope d) (F : Set (Vec d))
    (hF : P.IsFaceDim k F) : ∃ v : P.Vertex, v.val ∈ F := by
  have he : IsExposed ℝ P.vertexHull.carrier F := by simpa using hF.2.1
  have hh : F = convexHull ℝ (P.carrier.extremePoints ℝ ∩ F) := by
    simpa [Polytope.vertexHull] using Geometry.exposed_face_determined_by_generators P.vertexHull F he
  obtain ⟨x, hx⟩ := convexHull_nonempty_iff.mp (hh ▸ hF.1)
  exact ⟨⟨x, hx.1⟩, hx.2⟩

/-- The missing old facet has exactly its old vertices embedded in height zero;
neither suspension apex lies on it. -/
theorem suspension_vertices_on_missing_facet {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : P.Facet) (hv : v.val ∉ F.val) :
    (suspension P v).carrier.extremePoints ℝ ∩ (embed '' F.val) =
      embed '' (P.carrier.extremePoints ℝ ∩ F.val) := by
  ext y
  constructor
  · rintro ⟨hy, x, hxF, rfl⟩
    exact ⟨x, ⟨original_vertex_of_embedded_extreme P v x (F.property.2.2.1.subset hxF) hy, hxF⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxF⟩, rfl⟩
    have hxv : (⟨x, hx⟩ : P.Vertex) ≠ v := by
      intro he
      exact hv ((congrArg Subtype.val he) ▸ hxF)
    exact ⟨retained_vertex P v ⟨x, hx⟩ hxv, x, hxF, rfl⟩

theorem suspension_missing_facet_vertex_count {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : P.Facet) (hv : v.val ∉ F.val) :
    Nat.card ↥((suspension P v).carrier.extremePoints ℝ ∩ (embed '' F.val)) =
      Nat.card ↥(P.carrier.extremePoints ℝ ∩ F.val) := by
  rw [Nat.card_coe_set_eq, suspension_vertices_on_missing_facet P v F hv]
  exact Set.ncard_image_of_injective _ embed_injective

/-- Every suspension facet containing the embedded old facet receives that
old facet's label, including both possible pyramid facets. -/
theorem oldFacet_eq_of_contains_embedded_facet {d : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) (v : P.Vertex) (hd : 0 < d)
    (F : P.Facet) (H : (suspension P v).Facet) (hFH : embed '' F.val ⊆ H.val) :
    oldFacet P hP v hd H = F := by
  apply Eq.symm
  apply Geometry.facet_eq_of_subset P F (oldFacet P hP v hd H)
  intro x hx
  exact (oldFacet_section P hP v hd H x).mp (hFH ⟨x, hx, rfl⟩)

end Hirsch13.Lift
