import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck072 : ValidFacet vertices (facets 72) := by decide
theorem facetCodeCheck072 : memberCode (facets 72).members = facetCode 72 := by decide
theorem facetSize072 : (facets 72).members.card = 5 := by decide
theorem facetBasisCovers072 : ∀ j ∈ (facets 72).members, ∃ k : Fin 5, (facets 72).basis k = j := by decide

theorem facetCheck073 : ValidFacet vertices (facets 73) := by decide
theorem facetCodeCheck073 : memberCode (facets 73).members = facetCode 73 := by decide
theorem facetSize073 : (facets 73).members.card = 5 := by decide
theorem facetBasisCovers073 : ∀ j ∈ (facets 73).members, ∃ k : Fin 5, (facets 73).basis k = j := by decide

theorem facetCheck074 : ValidFacet vertices (facets 74) := by decide
theorem facetCodeCheck074 : memberCode (facets 74).members = facetCode 74 := by decide
theorem facetSize074 : (facets 74).members.card = 5 := by decide
theorem facetBasisCovers074 : ∀ j ∈ (facets 74).members, ∃ k : Fin 5, (facets 74).basis k = j := by decide

theorem facetCheck075 : ValidFacet vertices (facets 75) := by decide
theorem facetCodeCheck075 : memberCode (facets 75).members = facetCode 75 := by decide
theorem facetSize075 : (facets 75).members.card = 5 := by decide
theorem facetBasisCovers075 : ∀ j ∈ (facets 75).members, ∃ k : Fin 5, (facets 75).basis k = j := by decide

theorem facetCheck076 : ValidFacet vertices (facets 76) := by decide
theorem facetCodeCheck076 : memberCode (facets 76).members = facetCode 76 := by decide
theorem facetSize076 : (facets 76).members.card = 5 := by decide
theorem facetBasisCovers076 : ∀ j ∈ (facets 76).members, ∃ k : Fin 5, (facets 76).basis k = j := by decide

theorem facetCheck077 : ValidFacet vertices (facets 77) := by decide
theorem facetCodeCheck077 : memberCode (facets 77).members = facetCode 77 := by decide
theorem facetSize077 : (facets 77).members.card = 5 := by decide
theorem facetBasisCovers077 : ∀ j ∈ (facets 77).members, ∃ k : Fin 5, (facets 77).basis k = j := by decide

theorem facetCheck078 : ValidFacet vertices (facets 78) := by decide
theorem facetCodeCheck078 : memberCode (facets 78).members = facetCode 78 := by decide
theorem facetSize078 : (facets 78).members.card = 5 := by decide
theorem facetBasisCovers078 : ∀ j ∈ (facets 78).members, ∃ k : Fin 5, (facets 78).basis k = j := by decide

theorem facetCheck079 : ValidFacet vertices (facets 79) := by decide
theorem facetCodeCheck079 : memberCode (facets 79).members = facetCode 79 := by decide
theorem facetSize079 : (facets 79).members.card = 5 := by decide
theorem facetBasisCovers079 : ∀ j ∈ (facets 79).members, ∃ k : Fin 5, (facets 79).basis k = j := by decide



end Hirsch13.Data
