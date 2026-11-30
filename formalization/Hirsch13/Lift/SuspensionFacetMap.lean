import Hirsch13.Lift.SuspensionSections
import Hirsch13.Graph.Collapse

noncomputable section
namespace Hirsch13.Lift

/-- The old facet is recovered from the actual height-zero section. -/
def oldFacet {d : ℕ} (P : Polytope d) (hP : P.FullDimensional) (v : P.Vertex)
    (hd : 0 < d) (H : (suspension P v).Facet) : P.Facet :=
  (suspension_facet_classification P hP v hd H).choose

theorem oldFacet_section {d : ℕ} (P : Polytope d) (hP : P.FullDimensional) (v : P.Vertex)
    (hd : 0 < d) (H : (suspension P v).Facet) (x : Vec d) :
    embed x ∈ H.val ↔ x ∈ (oldFacet P hP v hd H).val :=
  (suspension_facet_classification P hP v hd H).choose_spec.1 x

/-- Height-zero sections of adjacent new facets are either the same old facet
or meet in a genuine old ridge. The lower dimension bound excludes the
one-dimensional old facet graph, whose ridges would be empty. -/
theorem oldFacet_edgeCollapsing {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (hd : 2 ≤ d) :
    Graph.EdgeCollapsing (suspension P v).facetGraph P.facetGraph
      (oldFacet P hP v (by omega)) := by
  intro H K hHK
  let F := oldFacet P hP v (by omega) H
  let G := oldFacet P hP v (by omega) K
  by_cases he : F = G
  · exact Or.inl he
  · right
    refine ⟨he, hd, ?_, F.property.2.2.1.inter G.property.2.2.1, ?_⟩
    · have hrank : 0 < Module.finrank ℝ (vectorSpan ℝ (H.val ∩ K.val)) := by
        rw [hHK.2.2.2.2]
        omega
      obtain ⟨x, hx, hxR⟩ := exposed_has_old_generator P v (H.val ∩ K.val)
        hHK.2.2.1 hHK.2.2.2.1 hrank
      exact ⟨x, (oldFacet_section P hP v (by omega) H x).mp hxR.1,
        (oldFacet_section P hP v (by omega) K x).mp hxR.2⟩
    · have hsection : ∀ x, embed x ∈ H.val ∩ K.val ↔ x ∈ F.val ∩ G.val := by
        intro x
        exact and_congr (oldFacet_section P hP v (by omega) H x)
          (oldFacet_section P hP v (by omega) K x)
      have hrank : 0 < Module.finrank ℝ (vectorSpan ℝ (H.val ∩ K.val)) := by
        rw [hHK.2.2.2.2]
        omega
      obtain ⟨x, hx, hxR⟩ := exposed_has_old_generator P v (H.val ∩ K.val)
        hHK.2.2.1 hHK.2.2.2.1 hrank
      have hI : (F.val ∩ G.val).Nonempty := ⟨x, (hsection x).mp hxR⟩
      have hlo := exposed_rank_le_section_add_one P v (H.val ∩ K.val)
        hHK.2.2.1 hHK.2.2.2.1 (F.val ∩ G.val) hI hsection
      rw [hHK.2.2.2.2] at hlo
      have hhi := Submodule.finrank_mono
        (vectorSpan_mono ℝ (Set.inter_subset_left : F.val ∩ G.val ⊆ F.val))
      rw [F.property.2.2.2] at hhi
      have hneq : Module.finrank ℝ (vectorSpan ℝ (F.val ∩ G.val)) ≠ d - 1 := by
        intro hr
        have heq := Geometry.face_eq_of_subset_of_same_dim P (F.val ∩ G.val) F.val
          ⟨hI, F.property.2.2.1.inter G.property.2.2.1, hr⟩ F.property.2 Set.inter_subset_left
        apply he
        apply Geometry.facet_eq_of_subset P F G
        intro x hx
        exact ((heq.symm ▸ hx) : x ∈ F.val ∩ G.val).2
      change Module.finrank ℝ (vectorSpan ℝ (F.val ∩ G.val)) = d - 2
      omega

theorem suspension_edist_comparison {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (hd : 2 ≤ d) (H K : (suspension P v).Facet) :
    P.facetGraph.edist (oldFacet P hP v (by omega) H) (oldFacet P hP v (by omega) K) ≤
      (suspension P v).facetGraph.edist H K :=
  Graph.edist_image_le _ _ _ (oldFacet_edgeCollapsing P hP v hd) H K

end Hirsch13.Lift
