import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck032 : ValidFacet vertices (facets 32) := by decide
theorem facetCodeCheck032 : memberCode (facets 32).members = facetCode 32 := by decide
theorem facetSize032 : (facets 32).members.card = 5 := by decide
theorem facetBasisCovers032 : ∀ j ∈ (facets 32).members, ∃ k : Fin 5, (facets 32).basis k = j := by decide

theorem facetCheck033 : ValidFacet vertices (facets 33) := by decide
theorem facetCodeCheck033 : memberCode (facets 33).members = facetCode 33 := by decide
theorem facetSize033 : (facets 33).members.card = 5 := by decide
theorem facetBasisCovers033 : ∀ j ∈ (facets 33).members, ∃ k : Fin 5, (facets 33).basis k = j := by decide

theorem facetCheck034 : ValidFacet vertices (facets 34) := by decide
theorem facetCodeCheck034 : memberCode (facets 34).members = facetCode 34 := by decide
theorem facetSize034 : (facets 34).members.card = 5 := by decide
theorem facetBasisCovers034 : ∀ j ∈ (facets 34).members, ∃ k : Fin 5, (facets 34).basis k = j := by decide

theorem facetCheck035 : ValidFacet vertices (facets 35) := by decide
theorem facetCodeCheck035 : memberCode (facets 35).members = facetCode 35 := by decide
theorem facetSize035 : (facets 35).members.card = 5 := by decide
theorem facetBasisCovers035 : ∀ j ∈ (facets 35).members, ∃ k : Fin 5, (facets 35).basis k = j := by decide

theorem facetCheck036 : ValidFacet vertices (facets 36) := by decide
theorem facetCodeCheck036 : memberCode (facets 36).members = facetCode 36 := by decide
theorem facetSize036 : (facets 36).members.card = 5 := by decide
theorem facetBasisCovers036 : ∀ j ∈ (facets 36).members, ∃ k : Fin 5, (facets 36).basis k = j := by decide

theorem facetCheck037 : ValidFacet vertices (facets 37) := by decide
theorem facetCodeCheck037 : memberCode (facets 37).members = facetCode 37 := by decide
theorem facetSize037 : (facets 37).members.card = 5 := by decide
theorem facetBasisCovers037 : ∀ j ∈ (facets 37).members, ∃ k : Fin 5, (facets 37).basis k = j := by decide

theorem facetCheck038 : ValidFacet vertices (facets 38) := by decide
theorem facetCodeCheck038 : memberCode (facets 38).members = facetCode 38 := by decide
theorem facetSize038 : (facets 38).members.card = 5 := by decide
theorem facetBasisCovers038 : ∀ j ∈ (facets 38).members, ∃ k : Fin 5, (facets 38).basis k = j := by decide

theorem facetCheck039 : ValidFacet vertices (facets 39) := by decide
theorem facetCodeCheck039 : memberCode (facets 39).members = facetCode 39 := by decide
theorem facetSize039 : (facets 39).members.card = 5 := by decide
theorem facetBasisCovers039 : ∀ j ∈ (facets 39).members, ∃ k : Fin 5, (facets 39).basis k = j := by decide



end Hirsch13.Data
