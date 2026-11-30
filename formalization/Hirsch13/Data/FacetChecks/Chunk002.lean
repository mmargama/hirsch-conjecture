import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck016 : ValidFacet vertices (facets 16) := by decide
theorem facetCodeCheck016 : memberCode (facets 16).members = facetCode 16 := by decide
theorem facetSize016 : (facets 16).members.card = 5 := by decide
theorem facetBasisCovers016 : ∀ j ∈ (facets 16).members, ∃ k : Fin 5, (facets 16).basis k = j := by decide

theorem facetCheck017 : ValidFacet vertices (facets 17) := by decide
theorem facetCodeCheck017 : memberCode (facets 17).members = facetCode 17 := by decide
theorem facetSize017 : (facets 17).members.card = 5 := by decide
theorem facetBasisCovers017 : ∀ j ∈ (facets 17).members, ∃ k : Fin 5, (facets 17).basis k = j := by decide

theorem facetCheck018 : ValidFacet vertices (facets 18) := by decide
theorem facetCodeCheck018 : memberCode (facets 18).members = facetCode 18 := by decide
theorem facetSize018 : (facets 18).members.card = 5 := by decide
theorem facetBasisCovers018 : ∀ j ∈ (facets 18).members, ∃ k : Fin 5, (facets 18).basis k = j := by decide

theorem facetCheck019 : ValidFacet vertices (facets 19) := by decide
theorem facetCodeCheck019 : memberCode (facets 19).members = facetCode 19 := by decide
theorem facetSize019 : (facets 19).members.card = 5 := by decide
theorem facetBasisCovers019 : ∀ j ∈ (facets 19).members, ∃ k : Fin 5, (facets 19).basis k = j := by decide

theorem facetCheck020 : ValidFacet vertices (facets 20) := by decide
theorem facetCodeCheck020 : memberCode (facets 20).members = facetCode 20 := by decide
theorem facetSize020 : (facets 20).members.card = 5 := by decide
theorem facetBasisCovers020 : ∀ j ∈ (facets 20).members, ∃ k : Fin 5, (facets 20).basis k = j := by decide

theorem facetCheck021 : ValidFacet vertices (facets 21) := by decide
theorem facetCodeCheck021 : memberCode (facets 21).members = facetCode 21 := by decide
theorem facetSize021 : (facets 21).members.card = 5 := by decide
theorem facetBasisCovers021 : ∀ j ∈ (facets 21).members, ∃ k : Fin 5, (facets 21).basis k = j := by decide

theorem facetCheck022 : ValidFacet vertices (facets 22) := by decide
theorem facetCodeCheck022 : memberCode (facets 22).members = facetCode 22 := by decide
theorem facetSize022 : (facets 22).members.card = 5 := by decide
theorem facetBasisCovers022 : ∀ j ∈ (facets 22).members, ∃ k : Fin 5, (facets 22).basis k = j := by decide

theorem facetCheck023 : ValidFacet vertices (facets 23) := by decide
theorem facetCodeCheck023 : memberCode (facets 23).members = facetCode 23 := by decide
theorem facetSize023 : (facets 23).members.card = 5 := by decide
theorem facetBasisCovers023 : ∀ j ∈ (facets 23).members, ∃ k : Fin 5, (facets 23).basis k = j := by decide



end Hirsch13.Data
