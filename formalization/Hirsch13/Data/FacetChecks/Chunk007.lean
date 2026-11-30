import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck056 : ValidFacet vertices (facets 56) := by decide
theorem facetCodeCheck056 : memberCode (facets 56).members = facetCode 56 := by decide
theorem facetSize056 : (facets 56).members.card = 5 := by decide
theorem facetBasisCovers056 : ∀ j ∈ (facets 56).members, ∃ k : Fin 5, (facets 56).basis k = j := by decide

theorem facetCheck057 : ValidFacet vertices (facets 57) := by decide
theorem facetCodeCheck057 : memberCode (facets 57).members = facetCode 57 := by decide
theorem facetSize057 : (facets 57).members.card = 5 := by decide
theorem facetBasisCovers057 : ∀ j ∈ (facets 57).members, ∃ k : Fin 5, (facets 57).basis k = j := by decide

theorem facetCheck058 : ValidFacet vertices (facets 58) := by decide
theorem facetCodeCheck058 : memberCode (facets 58).members = facetCode 58 := by decide
theorem facetSize058 : (facets 58).members.card = 5 := by decide
theorem facetBasisCovers058 : ∀ j ∈ (facets 58).members, ∃ k : Fin 5, (facets 58).basis k = j := by decide

theorem facetCheck059 : ValidFacet vertices (facets 59) := by decide
theorem facetCodeCheck059 : memberCode (facets 59).members = facetCode 59 := by decide
theorem facetSize059 : (facets 59).members.card = 5 := by decide
theorem facetBasisCovers059 : ∀ j ∈ (facets 59).members, ∃ k : Fin 5, (facets 59).basis k = j := by decide

theorem facetCheck060 : ValidFacet vertices (facets 60) := by decide
theorem facetCodeCheck060 : memberCode (facets 60).members = facetCode 60 := by decide
theorem facetSize060 : (facets 60).members.card = 5 := by decide
theorem facetBasisCovers060 : ∀ j ∈ (facets 60).members, ∃ k : Fin 5, (facets 60).basis k = j := by decide

theorem facetCheck061 : ValidFacet vertices (facets 61) := by decide
theorem facetCodeCheck061 : memberCode (facets 61).members = facetCode 61 := by decide
theorem facetSize061 : (facets 61).members.card = 5 := by decide
theorem facetBasisCovers061 : ∀ j ∈ (facets 61).members, ∃ k : Fin 5, (facets 61).basis k = j := by decide

theorem facetCheck062 : ValidFacet vertices (facets 62) := by decide
theorem facetCodeCheck062 : memberCode (facets 62).members = facetCode 62 := by decide
theorem facetSize062 : (facets 62).members.card = 5 := by decide
theorem facetBasisCovers062 : ∀ j ∈ (facets 62).members, ∃ k : Fin 5, (facets 62).basis k = j := by decide

theorem facetCheck063 : ValidFacet vertices (facets 63) := by decide
theorem facetCodeCheck063 : memberCode (facets 63).members = facetCode 63 := by decide
theorem facetSize063 : (facets 63).members.card = 5 := by decide
theorem facetBasisCovers063 : ∀ j ∈ (facets 63).members, ∃ k : Fin 5, (facets 63).basis k = j := by decide



end Hirsch13.Data
