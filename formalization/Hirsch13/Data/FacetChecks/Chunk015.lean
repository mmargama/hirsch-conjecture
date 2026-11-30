import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck120 : ValidFacet vertices (facets 120) := by decide
theorem facetCodeCheck120 : memberCode (facets 120).members = facetCode 120 := by decide
theorem facetSize120 : (facets 120).members.card = 5 := by decide
theorem facetBasisCovers120 : ∀ j ∈ (facets 120).members, ∃ k : Fin 5, (facets 120).basis k = j := by decide

theorem facetCheck121 : ValidFacet vertices (facets 121) := by decide
theorem facetCodeCheck121 : memberCode (facets 121).members = facetCode 121 := by decide
theorem facetSize121 : (facets 121).members.card = 5 := by decide
theorem facetBasisCovers121 : ∀ j ∈ (facets 121).members, ∃ k : Fin 5, (facets 121).basis k = j := by decide

theorem facetCheck122 : ValidFacet vertices (facets 122) := by decide
theorem facetCodeCheck122 : memberCode (facets 122).members = facetCode 122 := by decide
theorem facetSize122 : (facets 122).members.card = 5 := by decide
theorem facetBasisCovers122 : ∀ j ∈ (facets 122).members, ∃ k : Fin 5, (facets 122).basis k = j := by decide

theorem facetCheck123 : ValidFacet vertices (facets 123) := by decide
theorem facetCodeCheck123 : memberCode (facets 123).members = facetCode 123 := by decide
theorem facetSize123 : (facets 123).members.card = 5 := by decide
theorem facetBasisCovers123 : ∀ j ∈ (facets 123).members, ∃ k : Fin 5, (facets 123).basis k = j := by decide

theorem facetCheck124 : ValidFacet vertices (facets 124) := by decide
theorem facetCodeCheck124 : memberCode (facets 124).members = facetCode 124 := by decide
theorem facetSize124 : (facets 124).members.card = 5 := by decide
theorem facetBasisCovers124 : ∀ j ∈ (facets 124).members, ∃ k : Fin 5, (facets 124).basis k = j := by decide

theorem facetCheck125 : ValidFacet vertices (facets 125) := by decide
theorem facetCodeCheck125 : memberCode (facets 125).members = facetCode 125 := by decide
theorem facetSize125 : (facets 125).members.card = 5 := by decide
theorem facetBasisCovers125 : ∀ j ∈ (facets 125).members, ∃ k : Fin 5, (facets 125).basis k = j := by decide

theorem facetCheck126 : ValidFacet vertices (facets 126) := by decide
theorem facetCodeCheck126 : memberCode (facets 126).members = facetCode 126 := by decide
theorem facetSize126 : (facets 126).members.card = 5 := by decide
theorem facetBasisCovers126 : ∀ j ∈ (facets 126).members, ∃ k : Fin 5, (facets 126).basis k = j := by decide

theorem facetCheck127 : ValidFacet vertices (facets 127) := by decide
theorem facetCodeCheck127 : memberCode (facets 127).members = facetCode 127 := by decide
theorem facetSize127 : (facets 127).members.card = 5 := by decide
theorem facetBasisCovers127 : ∀ j ∈ (facets 127).members, ∃ k : Fin 5, (facets 127).basis k = j := by decide



end Hirsch13.Data
