import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck096 : ValidFacet vertices (facets 96) := by decide
theorem facetCodeCheck096 : memberCode (facets 96).members = facetCode 96 := by decide
theorem facetSize096 : (facets 96).members.card = 5 := by decide
theorem facetBasisCovers096 : ∀ j ∈ (facets 96).members, ∃ k : Fin 5, (facets 96).basis k = j := by decide

theorem facetCheck097 : ValidFacet vertices (facets 97) := by decide
theorem facetCodeCheck097 : memberCode (facets 97).members = facetCode 97 := by decide
theorem facetSize097 : (facets 97).members.card = 5 := by decide
theorem facetBasisCovers097 : ∀ j ∈ (facets 97).members, ∃ k : Fin 5, (facets 97).basis k = j := by decide

theorem facetCheck098 : ValidFacet vertices (facets 98) := by decide
theorem facetCodeCheck098 : memberCode (facets 98).members = facetCode 98 := by decide
theorem facetSize098 : (facets 98).members.card = 5 := by decide
theorem facetBasisCovers098 : ∀ j ∈ (facets 98).members, ∃ k : Fin 5, (facets 98).basis k = j := by decide

theorem facetCheck099 : ValidFacet vertices (facets 99) := by decide
theorem facetCodeCheck099 : memberCode (facets 99).members = facetCode 99 := by decide
theorem facetSize099 : (facets 99).members.card = 5 := by decide
theorem facetBasisCovers099 : ∀ j ∈ (facets 99).members, ∃ k : Fin 5, (facets 99).basis k = j := by decide

theorem facetCheck100 : ValidFacet vertices (facets 100) := by decide
theorem facetCodeCheck100 : memberCode (facets 100).members = facetCode 100 := by decide
theorem facetSize100 : (facets 100).members.card = 5 := by decide
theorem facetBasisCovers100 : ∀ j ∈ (facets 100).members, ∃ k : Fin 5, (facets 100).basis k = j := by decide

theorem facetCheck101 : ValidFacet vertices (facets 101) := by decide
theorem facetCodeCheck101 : memberCode (facets 101).members = facetCode 101 := by decide
theorem facetSize101 : (facets 101).members.card = 5 := by decide
theorem facetBasisCovers101 : ∀ j ∈ (facets 101).members, ∃ k : Fin 5, (facets 101).basis k = j := by decide

theorem facetCheck102 : ValidFacet vertices (facets 102) := by decide
theorem facetCodeCheck102 : memberCode (facets 102).members = facetCode 102 := by decide
theorem facetSize102 : (facets 102).members.card = 5 := by decide
theorem facetBasisCovers102 : ∀ j ∈ (facets 102).members, ∃ k : Fin 5, (facets 102).basis k = j := by decide

theorem facetCheck103 : ValidFacet vertices (facets 103) := by decide
theorem facetCodeCheck103 : memberCode (facets 103).members = facetCode 103 := by decide
theorem facetSize103 : (facets 103).members.card = 5 := by decide
theorem facetBasisCovers103 : ∀ j ∈ (facets 103).members, ∃ k : Fin 5, (facets 103).basis k = j := by decide



end Hirsch13.Data
