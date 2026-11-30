import Hirsch13.Lift.TransverseClassification

namespace Hirsch13.Lift

theorem edgeCollapsing_of_transverse_labels {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (B : Set (Vec d)) (hB : P.IsRidge B) (hgen : GenericFaceVertex P v B)
    (q : Vec d) (t : ℝ)
    (label : (push P v q t).Facet → P.Facet)
    (hlabel : ∀ H, oldTrace P v q t H.val ⊆ (label H).val) :
    Graph.EdgeCollapsing (push P v q t).facetGraph P.facetGraph label := by
  intro H K hHK
  by_cases he : label H = label K
  · exact Or.inl he
  · right
    let F := label H
    let G := label K
    let R := H.val ∩ K.val
    let S := oldTrace P v q t R
    have hS : S.Nonempty := oldTrace_nonempty P v q t R hHK.2.2.1 hHK.2.2.2.1
    have hSI : S ⊆ F.val ∩ G.val := by
      rintro x ⟨hx, hxR⟩
      exact ⟨hlabel H ⟨hx, hxR.1⟩, hlabel K ⟨hx, hxR.2⟩⟩
    have hlo := transverse_trace_rank_of_le_marked_rank P v B hgen q t R
      hHK.2.2.1 hHK.2.2.2.1 (by rw [hHK.2.2.2.2, hB.2.2.2])
    change Module.finrank ℝ (vectorSpan ℝ R) ≤ Module.finrank ℝ (vectorSpan ℝ S) at hlo
    have hRdim : Module.finrank ℝ (vectorSpan ℝ R) = d - 2 := hHK.2.2.2.2
    rw [hRdim] at hlo
    have hIlo := hlo.trans (Submodule.finrank_mono (vectorSpan_mono ℝ hSI))
    have hIhi := Submodule.finrank_mono (vectorSpan_mono ℝ
      (Set.inter_subset_left : F.val ∩ G.val ⊆ F.val))
    rw [F.property.2.2.2] at hIhi
    have hIne : (F.val ∩ G.val).Nonempty := hS.mono hSI
    have hneq : Module.finrank ℝ (vectorSpan ℝ (F.val ∩ G.val)) ≠ d - 1 := by
      intro hd
      apply he
      exact facets_eq_of_common_spanning_set P F G (F.val ∩ G.val) hIne
        Set.inter_subset_left Set.inter_subset_right hd.ge
    refine ⟨he, hHK.2.1, hIne, F.property.2.2.1.inter G.property.2.2.1, ?_⟩
    change Module.finrank ℝ (vectorSpan ℝ (F.val ∩ G.val)) = d - 2
    omega


/-- Arbitrary sufficiently small one-vertex displacements have actual old
facet labels. Inwardness is not needed for containment, but it was needed
for the earlier unrestricted trace-rank theorem. -/
theorem displacement_facets_refine_locally {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (q : Vec d) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → (push P v q t).FullDimensional ∧
      ∀ H : (push P v q t).Facet, ∃ F : P.Facet, oldTrace P v q t H.val ⊆ F.val := by
  have hPv : P.vertexHull.FullDimensional := by
    change affineSpan ℝ P.vertexHull.carrier = ⊤
    rw [P.vertexHull_carrier]
    exact hP
  obtain ⟨ε, hε, hh⟩ := facets_refine_locally P.vertexHull hPv (pushConfiguration P v q)
    (pushConfiguration_continuous P v q) (pushConfiguration_zero P v q)
  refine ⟨ε, hε, ?_⟩
  intro t ht
  refine ⟨(hh t ht).1, ?_⟩
  intro H
  obtain ⟨G, hG⟩ := (hh t ht).2 H
  let F : P.Facet := ⟨G.val, (Polytope.isFacet_congr P.vertexHull_carrier G.val).mp G.property⟩
  refine ⟨F, ?_⟩
  rintro x ⟨hx, hxH⟩
  exact hG ⟨x, (P.mem_vertexHull_generators x).mpr hx⟩ hxH

/-- Genericity at a marked ridge supplies the additional rank control needed
for an actual facet-graph map under arbitrary small transverse displacement. -/
theorem exists_small_transverse_facet_map {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (B : Set (Vec d)) (hB : P.IsRidge B) (hgen : GenericFaceVertex P v B)
    (q : Vec d) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∃ label : (push P v q t).Facet → P.Facet,
      (∀ H, oldTrace P v q t H.val ⊆ (label H).val) ∧
      Graph.EdgeCollapsing (push P v q t).facetGraph P.facetGraph label ∧
      ∀ H K, P.facetGraph.edist (label H) (label K) ≤ (push P v q t).facetGraph.edist H K := by
  classical
  obtain ⟨ε, hε, hh⟩ := displacement_facets_refine_locally P hP v q
  refine ⟨ε, hε, ?_⟩
  intro t ht
  let label : (push P v q t).Facet → P.Facet := fun H => ((hh t ht).2 H).choose
  have hlabel : ∀ H, oldTrace P v q t H.val ⊆ (label H).val :=
    fun H => ((hh t ht).2 H).choose_spec
  have hc := edgeCollapsing_of_transverse_labels P v B hB hgen q t label hlabel
  exact ⟨label, hlabel, hc, Graph.edist_image_le _ _ label hc⟩

end Hirsch13.Lift
