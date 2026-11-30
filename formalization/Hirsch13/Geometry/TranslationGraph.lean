import Hirsch13.Geometry.Translation

noncomputable section
namespace Hirsch13.Geometry

theorem translatePolytope_isFacet {d : ℕ} (P : Polytope d) (c : Vec d) (F : Set (Vec d)) :
    (translatePolytope P c).IsFacet (translateSet c F) ↔ P.IsFacet F := by
  exact and_congr_right (fun _ => translatePolytope_isFaceDim P c F)

def translatedFacet {d : ℕ} (P : Polytope d) (c : Vec d) (F : P.Facet) :
    (translatePolytope P c).Facet :=
  ⟨translateSet c F.val, (translatePolytope_isFacet P c F.val).mpr F.property⟩

theorem translatedFacet_bijective {d : ℕ} (P : Polytope d) (c : Vec d) :
    Function.Bijective (translatedFacet P c) := by
  constructor
  · intro F G he
    apply Subtype.ext
    have hh := congrArg (fun H : (translatePolytope P c).Facet => translateSet (-c) H.val) he
    simpa only [translatedFacet, translateSet_neg_cancel] using hh
  · intro G
    let F := translateSet (-c) G.val
    have he : translateSet c F = G.val := by simp [F, translateSet_comp]
    have hF : P.IsFacet F := (translatePolytope_isFacet P c F).mp (he.symm ▸ G.property)
    exact ⟨⟨F, hF⟩, Subtype.ext he⟩

def translationFacetEquiv {d : ℕ} (P : Polytope d) (c : Vec d) : P.Facet ≃ (translatePolytope P c).Facet :=
  Equiv.ofBijective (translatedFacet P c) (translatedFacet_bijective P c)

def translationFacetGraphIso {d : ℕ} (P : Polytope d) (c : Vec d) :
    P.facetGraph ≃g (translatePolytope P c).facetGraph where
  toEquiv := translationFacetEquiv P c
  map_rel_iff' := by
    intro F G
    have hinter : translateSet c F.val ∩ translateSet c G.val = translateSet c (F.val ∩ G.val) :=
      (Set.image_inter (show Function.Injective (fun x : Vec d => c + x) from fun _ _ he => add_left_cancel he)).symm
    change ((translatedFacet P c F) ≠ translatedFacet P c G ∧
      (translatePolytope P c).IsRidge (translateSet c F.val ∩ translateSet c G.val)) ↔
      F ≠ G ∧ P.IsRidge (F.val ∩ G.val)
    rw [hinter]
    constructor
    · rintro ⟨hne, hd, hface⟩
      exact ⟨fun he => hne (congrArg (translatedFacet P c) he), hd,
        (translatePolytope_isFaceDim P c _).mp hface⟩
    · rintro ⟨hne, hd, hface⟩
      exact ⟨fun he => hne ((translatedFacet_bijective P c).1 he), hd,
        (translatePolytope_isFaceDim P c _).mpr hface⟩

def translatedVertex {d : ℕ} (P : Polytope d) (c : Vec d) (v : P.Vertex) :
    (translatePolytope P c).Vertex :=
  ⟨c + v.val, by rw [translatePolytope_carrier]; exact translateSet_extreme c P.carrier v.val v.property⟩

theorem translatedVertex_bijective {d : ℕ} (P : Polytope d) (c : Vec d) :
    Function.Bijective (translatedVertex P c) := by
  constructor
  · intro v w he
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val he)
  · intro w
    have hext : (translatePolytope P c).carrier.extremePoints ℝ =
        translateSet c (P.carrier.extremePoints ℝ) := by
      rw [translatePolytope_carrier, translateSet_extremePoints]
    have hw := (Set.ext_iff.mp hext w.val).mp w.property
    obtain ⟨v, hv, he⟩ := hw
    exact ⟨⟨v, hv⟩, Subtype.ext he⟩

theorem translation_vertex_count {d : ℕ} (P : Polytope d) (c : Vec d) :
    Nat.card (translatePolytope P c).Vertex = Nat.card P.Vertex :=
  (Nat.card_congr (Equiv.ofBijective (translatedVertex P c) (translatedVertex_bijective P c))).symm

theorem translate_interior {d : ℕ} (P : Polytope d) (c x : Vec d) (hx : x ∈ interior P.carrier) :
    c + x ∈ interior (translatePolytope P c).carrier := by
  rw [translatePolytope_carrier]
  change (Homeomorph.addLeft c) x ∈ interior ((Homeomorph.addLeft c) '' P.carrier)
  rw [← (Homeomorph.addLeft c).image_interior]
  exact ⟨x, hx, rfl⟩

theorem translate_fullDimensional {d : ℕ} (P : Polytope d) (hP : P.FullDimensional) (c : Vec d) :
    (translatePolytope P c).FullDimensional := by
  obtain ⟨x, hx⟩ := interior_nonempty_of_fullDimensional P hP
  exact (convex_convexHull ℝ ((translatePolytope P c).generators : Set (Vec d))).interior_nonempty_iff_affineSpan_eq_top.mp
    ⟨c + x, translate_interior P c x hx⟩

/-- Centre a full-dimensional hull at a proved interior point. The actual
vertex count and genuine facet graph are preserved by the supplied maps. -/
theorem exists_centred_polytope {d : ℕ} (P : Polytope d) (hP : P.FullDimensional) :
    ∃ Q : Polytope d, (0 : Vec d) ∈ interior Q.carrier ∧ Q.FullDimensional ∧
      Nat.card Q.Vertex = Nat.card P.Vertex ∧ Nonempty (P.facetGraph ≃g Q.facetGraph) := by
  obtain ⟨x, hx⟩ := interior_nonempty_of_fullDimensional P hP
  refine ⟨translatePolytope P (-x), ?_, translate_fullDimensional P hP (-x),
    translation_vertex_count P (-x), ⟨translationFacetGraphIso P (-x)⟩⟩
  simpa using translate_interior P (-x) x hx

end Hirsch13.Geometry
