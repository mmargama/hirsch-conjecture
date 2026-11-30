import Hirsch13.Lift.FacialStability
import Hirsch13.Lift.PushFaceRank

namespace Hirsch13.Lift

theorem exists_facet_of_supported_indices {d : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) (I : Finset {x : Vec d // x ∈ P.generators})
    (hI : I.Nonempty) (hs : SupportedIndices (fun j : {x : Vec d // x ∈ P.generators} => j.val) I) :
    ∃ F : P.Facet, ∀ j ∈ I, j.val ∈ F.val := by
  obtain ⟨f, hf, c, hb, he⟩ := hs
  let X := P.carrier ∩ {x | f x = c}
  have hgen : ∀ x ∈ P.generators, f x ≤ c := fun x hx => hb ⟨x, hx⟩
  have hXne : X.Nonempty := by
    obtain ⟨j, hj⟩ := hI
    exact ⟨j.val, subset_convexHull ℝ _ j.property, he j hj⟩
  have hX : IsExposed ℝ P.carrier X :=
    Geometry.support_isExposed (P.generators : Set (Vec d)) f c hgen
  have hproper : X ≠ P.carrier := by
    intro hwhole
    have hconst : ∀ x ∈ P.carrier, f x = c := fun x hx =>
      (show x ∈ X from hwhole.symm ▸ hx).2
    have hall : ∀ x : Vec d, f x = c := fun x =>
      functional_constant_on_affineSpan f.toLinearMap P.carrier c hconst (by rw [hP]; trivial)
    have hc : c = 0 := by simpa using (hall 0).symm
    apply hf
    apply ContinuousLinearMap.ext
    intro x
    exact (hall x).trans hc
  obtain ⟨F, hXF⟩ := Geometry.exists_facet_containing_proper_exposed P hP X hXne hX hproper
  exact ⟨F, fun j hj => hXF ⟨subset_convexHull ℝ _ j.property, he j hj⟩⟩

/-- Every facet of a sufficiently small perturbation has its old generator
trace contained in an actual old facet. Uniqueness is a separate geometric
condition, proved for an inward one-vertex push. -/
theorem facets_refine_locally {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (q : ℝ → {x : Vec d // x ∈ P.generators} → Vec d)
    (hq : ∀ j, Continuous (fun t => q t j)) (hq0 : ∀ j, q 0 j = j.val) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      (perturbedPolytope P q t).FullDimensional ∧
      ∀ H : (perturbedPolytope P q t).Facet,
        ∃ F : P.Facet, ∀ j, q t j ∈ H.val → j.val ∈ F.val := by
  classical
  obtain ⟨εr, hr, hrefine⟩ := supported_indices_refine_locally q hq
  obtain ⟨εd, hd, hdim⟩ := fullDimensional_stable_under_perturbation P hP q
    (fun j => (hq j).continuousAt) hq0
  refine ⟨min εr εd, lt_min hr hd, ?_⟩
  intro t ht
  have hdimt := hdim t (ht.trans_le (min_le_right _ _))
  refine ⟨hdimt, ?_⟩
  intro H
  let I : Finset {x : Vec d // x ∈ P.generators} := Finset.univ.filter (fun j => q t j ∈ H.val)
  have hI : I.Nonempty := by
    have hHull := Geometry.exposed_eq_convexHull_generators (perturbedPolytope P q t) H.val
      H.property.2.1 H.property.2.2.1
    obtain ⟨y, hygen, hyH⟩ := convexHull_nonempty_iff.mp (hHull ▸ H.property.2.1)
    obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp hygen
    refine ⟨j, ?_⟩
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hej]
    exact hyH
  obtain ⟨f, hf, c, hb, he⟩ := Geometry.facet_support_nonzero (perturbedPolytope P q t) hdimt H
  have hs : SupportedIndices (q t) I := by
    refine ⟨f.toContinuousLinearMap, ?_, c, ?_, ?_⟩
    · intro he
      exact hf (congrArg ContinuousLinearMap.toLinearMap he)
    · intro j
      apply hb
      apply subset_convexHull ℝ ((perturbedPolytope P q t).generators : Set (Vec d))
      simp [perturbedPolytope]
    · intro j hj
      have hjH : q t j ∈ H.val := (Finset.mem_filter.mp hj).2
      exact (he ▸ hjH).2
  have hs0 := hrefine t (ht.trans_le (min_le_left _ _)) I hI hs
  have hzero : q 0 = (fun j : {x : Vec d // x ∈ P.generators} => j.val) := funext hq0
  rw [hzero] at hs0
  obtain ⟨F, hF⟩ := exists_facet_of_supported_indices P hP I hI hs0
  exact ⟨F, fun j hj => hF j (by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)⟩

end Hirsch13.Lift
