import Hirsch13.SeedBases
import Hirsch13.FacetCatalogue
import Hirsch13.Geometry.FacetGraph

noncomputable section
namespace Hirsch13
open Geometry Certificates
set_option maxRecDepth 8192

def commonIndices (i j : Fin 164) : Finset (Fin 18) :=
  (Data.facets i).members ∩ (Data.facets j).members

def commonPoint (i j : Fin 164) (k : {k : Fin 18 // k ∈ commonIndices i j}) : Vec 5 :=
  castPoint (Data.vertices k.val)

theorem listedFacet_inter_eq_hull (i j : Fin 164) :
    (listedFacet i).val ∩ (listedFacet j).val = convexHull ℝ (Set.range (commonPoint i j)) := by
  classical
  let f := dotLinear (castPoint (Data.facets i).normal)
  let g := dotLinear (castPoint (Data.facets j).normal)
  let c : ℝ := (Data.facets i).offset
  let d : ℝ := (Data.facets j).offset
  have hf : ∀ x ∈ (seed.generators : Set (Vec 5)), f x ≤ c :=
    fun x hx => seed_support_bound i x (subset_convexHull ℝ _ hx)
  have hg : ∀ x ∈ (seed.generators : Set (Vec 5)), g x ≤ d :=
    fun x hx => seed_support_bound j x (subset_convexHull ℝ _ hx)
  have heq := convexHull_inter_two_supports (seed.generators : Set (Vec 5)) f g c d hf hg
  change (listedFacet i).val ∩ (listedFacet j).val =
    convexHull ℝ ((seed.generators : Set (Vec 5)) ∩ {x | f x = c} ∩ {x | g x = d}) at heq
  rw [heq]
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx.1.1 with ⟨k, _, rfl⟩
    have hki := (generator_mem_face_iff Data.vertices (Data.facets i) (Data.all_facets_valid i) k).mp
      ⟨generator_mem_hull Data.vertices k, hx.1.2⟩
    have hkj := (generator_mem_face_iff Data.vertices (Data.facets j) (Data.all_facets_valid j) k).mp
      ⟨generator_mem_hull Data.vertices k, hx.2⟩
    exact ⟨⟨k, Finset.mem_inter.mpr ⟨hki, hkj⟩⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    have hi := (generator_mem_face_iff Data.vertices (Data.facets i) (Data.all_facets_valid i) k.val).mpr
      (Finset.mem_inter.mp k.property).1
    have hj := (generator_mem_face_iff Data.vertices (Data.facets j) (Data.all_facets_valid j) k.val).mpr
      (Finset.mem_inter.mp k.property).2
    refine ⟨⟨?_, hi.2⟩, hj.2⟩
    exact Finset.mem_image.mpr ⟨k.val, Finset.mem_univ _, rfl⟩

theorem commonPoint_affineIndependent (i j : Fin 164)
    (hn : i ≠ Data.negativeBase) (hp : i ≠ Data.positiveBase) :
    AffineIndependent ℝ (commonPoint i j) := by
  let e : {k : Fin 18 // k ∈ commonIndices i j} ↪
      {k : Fin 18 // k ∈ (Data.facets i).members} :=
    ⟨fun k => ⟨k.val, (Finset.mem_inter.mp k.property).1⟩, by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun x : {k : Fin 18 // k ∈ (Data.facets i).members} => x.val) h⟩
  simpa only [Function.comp_def, commonPoint, e] using
    (lateral_generators_affineIndependent i hn hp).comp_embedding e

theorem lateral_inter_ridge_iff (i j : Fin 164)
    (hn : i ≠ Data.negativeBase) (hp : i ≠ Data.positiveBase) :
    seed.IsRidge ((listedFacet i).val ∩ (listedFacet j).val) ↔ (commonIndices i j).card = 4 := by
  have hex := (listedFacet i).property.2.2.1.inter (listedFacet j).property.2.2.1
  have he := faceDim_iff_card_of_affineIndependent (k := 3) seed _ (commonPoint i j)
    (commonPoint_affineIndependent i j hn hp) hex (listedFacet_inter_eq_hull i j)
  change (2 ≤ 5 ∧ seed.IsFaceDim 3 _) ↔ _
  rw [and_iff_right (by decide : 2 ≤ 5)]
  simpa only [Fintype.card_coe] using he

theorem commonIndices_comm (i j : Fin 164) : commonIndices i j = commonIndices j i :=
  Finset.inter_comm _ _

theorem bases_common_empty : commonIndices Data.negativeBase Data.positiveBase = ∅ := by
  decide

theorem not_ridge_of_disjoint {F G : Set (Vec 5)} (h : Disjoint F G) :
    ¬seed.IsRidge (F ∩ G) := by
  intro hr
  obtain ⟨x, hx⟩ := hr.2.1
  exact Set.disjoint_left.mp h hx.1 hx.2

theorem distinct_inter_ridge_iff (i j : Fin 164) (hij : i ≠ j) :
    seed.IsRidge ((listedFacet i).val ∩ (listedFacet j).val) ↔ (commonIndices i j).card = 4 := by
  by_cases hi : i ≠ Data.negativeBase ∧ i ≠ Data.positiveBase
  · exact lateral_inter_ridge_iff i j hi.1 hi.2
  by_cases hj : j ≠ Data.negativeBase ∧ j ≠ Data.positiveBase
  · rw [Set.inter_comm, commonIndices_comm]
    exact lateral_inter_ridge_iff j i hj.1 hj.2
  have hi' : i = Data.negativeBase ∨ i = Data.positiveBase := by tauto
  have hj' : j = Data.negativeBase ∨ j = Data.positiveBase := by tauto
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact (hij rfl).elim
  · have hn := not_ridge_of_disjoint seed_bases_disjoint
    change ¬seed.IsRidge ((listedFacet Data.negativeBase).val ∩
      (listedFacet Data.positiveBase).val) at hn
    simp [hn, bases_common_empty]
  · have hn := not_ridge_of_disjoint seed_bases_disjoint.symm
    change ¬seed.IsRidge ((listedFacet Data.positiveBase).val ∩
      (listedFacet Data.negativeBase).val) at hn
    rw [commonIndices_comm, bases_common_empty]
    simp [hn]
  · exact (hij rfl).elim

theorem listedFacet_adj_iff (i j : Fin 164) :
    seed.facetGraph.Adj (listedFacet i) (listedFacet j) ↔
      i ≠ j ∧ (commonIndices i j).card = 4 := by
  constructor
  · rintro ⟨hne, hr⟩
    have hij : i ≠ j := fun h => hne (congrArg listedFacet h)
    exact ⟨hij, (distinct_inter_ridge_iff i j hij).mp hr⟩
  · rintro ⟨hij, hc⟩
    exact ⟨fun h => hij (listedFacet_injective h), (distinct_inter_ridge_iff i j hij).mpr hc⟩

def catalogueGraph : SimpleGraph (Fin 164) where
  Adj i j := i ≠ j ∧ (commonIndices i j).card = 4
  symm := by
    intro i j h
    exact ⟨h.1.symm, (commonIndices_comm i j) ▸ h.2⟩
  loopless := by intro i h; exact h.1 rfl

instance : DecidableRel catalogueGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (commonIndices i j).card = 4))

def catalogueGraphIso : catalogueGraph ≃g seed.facetGraph where
  toEquiv := geometricFacetEquiv
  map_rel_iff' := by
    intro i j
    exact listedFacet_adj_iff i j

end Hirsch13
