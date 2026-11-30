import Hirsch13.Lift.FacetRefinement
import Hirsch13.Graph.Collapse

namespace Hirsch13.Lift

theorem oldTrace_nonempty {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d) (t : ℝ)
    (R : Set (Vec d)) (hRne : R.Nonempty) (hR : IsExposed ℝ (push P v q t).carrier R) :
    (oldTrace P v q t R).Nonempty := by
  have hh := exposed_push_hull_trace P v q t R hRne hR
  obtain ⟨y, x, hx, hxy⟩ := convexHull_nonempty_iff.mp (hh ▸ hRne)
  exact ⟨x, hx⟩

theorem facets_eq_of_common_spanning_set {d : ℕ} (P : Polytope d) (F G : P.Facet)
    (S : Set (Vec d)) (hS : S.Nonempty) (hSF : S ⊆ F.val) (hSG : S ⊆ G.val)
    (hr : d - 1 ≤ Module.finrank ℝ (vectorSpan ℝ S)) : F = G := by
  have hIne : (F.val ∩ G.val).Nonempty := hS.mono (fun x hx => ⟨hSF hx, hSG hx⟩)
  have hlo := hr.trans (Submodule.finrank_mono (vectorSpan_mono ℝ
    (show S ⊆ F.val ∩ G.val from fun x hx => ⟨hSF hx, hSG hx⟩)))
  have hhi := Submodule.finrank_mono (vectorSpan_mono ℝ
    (Set.inter_subset_left : F.val ∩ G.val ⊆ F.val))
  rw [F.property.2.2.2] at hhi
  have hIdim := le_antisymm hhi hlo
  have he := Geometry.face_eq_of_subset_of_same_dim P (F.val ∩ G.val) F.val
    ⟨hIne, F.property.2.2.1.inter G.property.2.2.1, hIdim⟩ F.property.2 Set.inter_subset_left
  apply Geometry.facet_eq_of_subset P F G
  intro x hx
  exact ((he.symm ▸ hx) : x ∈ F.val ∩ G.val).2

/-- Every sufficiently small inward-push facet has a unique actual old facet
containing its original vertex trace. -/
theorem push_facets_refine_locally {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (q : Vec d) (hq : q ∈ P.carrier) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → (push P v q t).FullDimensional ∧
      ∀ H : (push P v q t).Facet, ∃! F : P.Facet, oldTrace P v q t H.val ⊆ F.val := by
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
  have hsub : oldTrace P v q t H.val ⊆ F.val := by
    rintro x ⟨hx, hxH⟩
    exact hG ⟨x, (P.mem_vertexHull_generators x).mpr hx⟩ hxH
  refine ⟨F, hsub, ?_⟩
  intro G' hG'
  apply facets_eq_of_common_spanning_set P G' F (oldTrace P v q t H.val)
    (oldTrace_nonempty P v q t H.val H.property.2.1 H.property.2.2.1) hG' hsub
  rw [← H.property.2.2.2]
  exact exposed_push_rank_le_oldTrace P v q hq t H.val H.property.2.1 H.property.2.2.1

/-- Once their geometric containment is proved, every choice of old-facet
labels collapses adjacency correctly. Nonempty ridges, including points in
dimension two, are handled by the same old-trace rank argument. -/
theorem edgeCollapsing_of_push_labels {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (q : Vec d) (hq : q ∈ P.carrier) (t : ℝ)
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
    have hlo := exposed_push_rank_le_oldTrace P v q hq t R hHK.2.2.1 hHK.2.2.2.1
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

/-- A realised small inward push comes with its actual facet-label map and
extended-distance comparison. No refinement property is a hypothesis. -/
theorem exists_small_push_facet_map {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (q : Vec d) (hq : q ∈ P.carrier) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∃ label : (push P v q t).Facet → P.Facet,
      (∀ H, oldTrace P v q t H.val ⊆ (label H).val) ∧
      Graph.EdgeCollapsing (push P v q t).facetGraph P.facetGraph label ∧
      ∀ H K, P.facetGraph.edist (label H) (label K) ≤ (push P v q t).facetGraph.edist H K := by
  classical
  obtain ⟨ε, hε, hh⟩ := push_facets_refine_locally P hP v q hq
  refine ⟨ε, hε, ?_⟩
  intro t ht
  let label : (push P v q t).Facet → P.Facet := fun H => ((hh t ht).2 H).exists.choose
  have hlabel : ∀ H, oldTrace P v q t H.val ⊆ (label H).val :=
    fun H => ((hh t ht).2 H).exists.choose_spec
  have hc := edgeCollapsing_of_push_labels P v q hq t label hlabel
  exact ⟨label, hlabel, hc, Graph.edist_image_le _ _ label hc⟩

end Hirsch13.Lift
