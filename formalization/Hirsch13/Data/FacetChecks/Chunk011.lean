import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck088 : ValidFacet vertices (facets 88) := by decide
theorem facetCodeCheck088 : memberCode (facets 88).members = facetCode 88 := by decide
theorem facetSize088 : (facets 88).members.card = 5 := by decide
theorem facetBasisCovers088 : ∀ j ∈ (facets 88).members, ∃ k : Fin 5, (facets 88).basis k = j := by decide

theorem facetCheck089 : ValidFacet vertices (facets 89) := by decide
theorem facetCodeCheck089 : memberCode (facets 89).members = facetCode 89 := by decide
theorem facetSize089 : (facets 89).members.card = 5 := by decide
theorem facetBasisCovers089 : ∀ j ∈ (facets 89).members, ∃ k : Fin 5, (facets 89).basis k = j := by decide

theorem facetCheck090 : ValidFacet vertices (facets 90) := by decide
theorem facetCodeCheck090 : memberCode (facets 90).members = facetCode 90 := by decide
theorem facetSize090 : (facets 90).members.card = 5 := by decide
theorem facetBasisCovers090 : ∀ j ∈ (facets 90).members, ∃ k : Fin 5, (facets 90).basis k = j := by decide

theorem facetCheck091 : ValidFacet vertices (facets 91) := by decide
theorem facetCodeCheck091 : memberCode (facets 91).members = facetCode 91 := by decide
theorem facetSize091 : (facets 91).members.card = 5 := by decide
theorem facetBasisCovers091 : ∀ j ∈ (facets 91).members, ∃ k : Fin 5, (facets 91).basis k = j := by decide

theorem facetCheck092 : ValidFacet vertices (facets 92) := by decide
theorem facetCodeCheck092 : memberCode (facets 92).members = facetCode 92 := by decide
theorem facetSize092 : (facets 92).members.card = 5 := by decide
theorem facetBasisCovers092 : ∀ j ∈ (facets 92).members, ∃ k : Fin 5, (facets 92).basis k = j := by decide

theorem facetCheck093 : ValidFacet vertices (facets 93) := by decide
theorem facetCodeCheck093 : memberCode (facets 93).members = facetCode 93 := by decide
theorem facetSize093 : (facets 93).members.card = 5 := by decide
theorem facetBasisCovers093 : ∀ j ∈ (facets 93).members, ∃ k : Fin 5, (facets 93).basis k = j := by decide

theorem facetCheck094 : ValidFacet vertices (facets 94) := by decide
theorem facetCodeCheck094 : memberCode (facets 94).members = facetCode 94 := by decide
theorem facetSize094 : (facets 94).members.card = 5 := by decide
theorem facetBasisCovers094 : ∀ j ∈ (facets 94).members, ∃ k : Fin 5, (facets 94).basis k = j := by decide

theorem facetCheck095 : ValidFacet vertices (facets 95) := by decide
theorem facetCodeCheck095 : memberCode (facets 95).members = facetCode 95 := by decide
theorem facetSize095 : (facets 95).members.card = 5 := by decide
theorem facetBasisCovers095 : ∀ j ∈ (facets 95).members, ∃ k : Fin 5, (facets 95).basis k = j := by decide



end Hirsch13.Data
