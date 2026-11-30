import Hirsch13.SeedDimension
import Hirsch13.Data.FacetChecks
import Hirsch13.Data.FacetDistinct

noncomputable section
namespace Hirsch13
open Geometry Certificates
set_option maxRecDepth 8192

def listedFacet (i : Fin 164) : seed.Facet :=
  ⟨faceOf Data.vertices (Data.facets i),
    facet_sound Data.vertices (Data.facets i) (Data.all_facets_valid i)⟩

theorem listedFacet_injective : Function.Injective listedFacet := by
  intro i j h
  apply Data.facet_members_injective
  have he : faceOf Data.vertices (Data.facets i) = faceOf Data.vertices (Data.facets j) :=
    congrArg Subtype.val h
  ext k
  rw [← generator_mem_face_iff _ _ (Data.all_facets_valid i),
    ← generator_mem_face_iff _ _ (Data.all_facets_valid j), he]

theorem at_least_164_facets : 164 ≤ Nat.card seed.Facet := by
  letI := finite_facets seed
  simpa using Nat.card_le_card_of_injective listedFacet listedFacet_injective

theorem lateral_generators_affineIndependent (i : Fin 164)
    (hn : i ≠ Data.negativeBase) (hp : i ≠ Data.positiveBase) :
    AffineIndependent ℝ
      (fun j : {j : Fin 18 // j ∈ (Data.facets i).members} => castPoint (Data.vertices j.val)) := by
  let f := Data.facets i
  have h := Data.all_facets_valid i
  have hi := facet_basis_affineIndependent Data.vertices f h
  let b : Fin 5 → {j : Fin 18 // j ∈ f.members} := fun k => ⟨f.basis k, h.2.2.1 k⟩
  have hb : Function.Bijective b := by
    constructor
    · intro x y he
      apply hi.injective
      have he' : f.basis x = f.basis y := congrArg Subtype.val he
      exact congrArg (fun j => castPoint (Data.vertices j)) he'
    · intro j
      obtain ⟨k, hk⟩ := Data.lateral_basis_covers i hn hp j.val j.property
      exact ⟨k, Subtype.ext hk⟩
  let e := Equiv.ofBijective b hb
  have he (j : {j : Fin 18 // j ∈ f.members}) : f.basis (e.symm j) = j.val :=
    congrArg Subtype.val (e.apply_symm_apply j)
  simpa only [Function.comp_def, Equiv.coe_toEmbedding, he] using
    hi.comp_embedding e.symm.toEmbedding

end Hirsch13
