import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck136 : ValidFacet vertices (facets 136) := by decide
theorem facetCodeCheck136 : memberCode (facets 136).members = facetCode 136 := by decide
theorem facetSize136 : (facets 136).members.card = 5 := by decide
theorem facetBasisCovers136 : ∀ j ∈ (facets 136).members, ∃ k : Fin 5, (facets 136).basis k = j := by decide

theorem facetCheck137 : ValidFacet vertices (facets 137) := by decide
theorem facetCodeCheck137 : memberCode (facets 137).members = facetCode 137 := by decide
theorem facetSize137 : (facets 137).members.card = 5 := by decide
theorem facetBasisCovers137 : ∀ j ∈ (facets 137).members, ∃ k : Fin 5, (facets 137).basis k = j := by decide

theorem facetCheck138 : ValidFacet vertices (facets 138) := by decide
theorem facetCodeCheck138 : memberCode (facets 138).members = facetCode 138 := by decide
theorem facetSize138 : (facets 138).members.card = 5 := by decide
theorem facetBasisCovers138 : ∀ j ∈ (facets 138).members, ∃ k : Fin 5, (facets 138).basis k = j := by decide

theorem facetCheck139 : ValidFacet vertices (facets 139) := by decide
theorem facetCodeCheck139 : memberCode (facets 139).members = facetCode 139 := by decide
theorem facetSize139 : (facets 139).members.card = 5 := by decide
theorem facetBasisCovers139 : ∀ j ∈ (facets 139).members, ∃ k : Fin 5, (facets 139).basis k = j := by decide

theorem facetCheck140 : ValidFacet vertices (facets 140) := by decide
theorem facetCodeCheck140 : memberCode (facets 140).members = facetCode 140 := by decide
theorem facetSize140 : (facets 140).members.card = 5 := by decide
theorem facetBasisCovers140 : ∀ j ∈ (facets 140).members, ∃ k : Fin 5, (facets 140).basis k = j := by decide

theorem facetCheck141 : ValidFacet vertices (facets 141) := by decide
theorem facetCodeCheck141 : memberCode (facets 141).members = facetCode 141 := by decide
theorem facetSize141 : (facets 141).members.card = 5 := by decide
theorem facetBasisCovers141 : ∀ j ∈ (facets 141).members, ∃ k : Fin 5, (facets 141).basis k = j := by decide

theorem facetCheck142 : ValidFacet vertices (facets 142) := by decide
theorem facetCodeCheck142 : memberCode (facets 142).members = facetCode 142 := by decide
theorem facetSize142 : (facets 142).members.card = 5 := by decide
theorem facetBasisCovers142 : ∀ j ∈ (facets 142).members, ∃ k : Fin 5, (facets 142).basis k = j := by decide

theorem facetCheck143 : ValidFacet vertices (facets 143) := by decide
theorem facetCodeCheck143 : memberCode (facets 143).members = facetCode 143 := by decide
theorem facetSize143 : (facets 143).members.card = 5 := by decide
theorem facetBasisCovers143 : ∀ j ∈ (facets 143).members, ∃ k : Fin 5, (facets 143).basis k = j := by decide



end Hirsch13.Data
