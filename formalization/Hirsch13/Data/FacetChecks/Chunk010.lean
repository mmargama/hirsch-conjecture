import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck080 : ValidFacet vertices (facets 80) := by decide
theorem facetCodeCheck080 : memberCode (facets 80).members = facetCode 80 := by decide
theorem facetSize080 : (facets 80).members.card = 5 := by decide
theorem facetBasisCovers080 : ∀ j ∈ (facets 80).members, ∃ k : Fin 5, (facets 80).basis k = j := by decide

theorem facetCheck081 : ValidFacet vertices (facets 81) := by decide
theorem facetCodeCheck081 : memberCode (facets 81).members = facetCode 81 := by decide
theorem facetSize081 : (facets 81).members.card = 5 := by decide
theorem facetBasisCovers081 : ∀ j ∈ (facets 81).members, ∃ k : Fin 5, (facets 81).basis k = j := by decide

theorem facetCheck082 : ValidFacet vertices (facets 82) := by decide
theorem facetCodeCheck082 : memberCode (facets 82).members = facetCode 82 := by decide
theorem facetSize082 : (facets 82).members.card = 5 := by decide
theorem facetBasisCovers082 : ∀ j ∈ (facets 82).members, ∃ k : Fin 5, (facets 82).basis k = j := by decide

theorem facetCheck083 : ValidFacet vertices (facets 83) := by decide
theorem facetCodeCheck083 : memberCode (facets 83).members = facetCode 83 := by decide
theorem facetSize083 : (facets 83).members.card = 5 := by decide
theorem facetBasisCovers083 : ∀ j ∈ (facets 83).members, ∃ k : Fin 5, (facets 83).basis k = j := by decide

theorem facetCheck084 : ValidFacet vertices (facets 84) := by decide
theorem facetCodeCheck084 : memberCode (facets 84).members = facetCode 84 := by decide
theorem facetSize084 : (facets 84).members.card = 5 := by decide
theorem facetBasisCovers084 : ∀ j ∈ (facets 84).members, ∃ k : Fin 5, (facets 84).basis k = j := by decide

theorem facetCheck085 : ValidFacet vertices (facets 85) := by decide
theorem facetCodeCheck085 : memberCode (facets 85).members = facetCode 85 := by decide
theorem facetSize085 : (facets 85).members.card = 5 := by decide
theorem facetBasisCovers085 : ∀ j ∈ (facets 85).members, ∃ k : Fin 5, (facets 85).basis k = j := by decide

theorem facetCheck086 : ValidFacet vertices (facets 86) := by decide
theorem facetCodeCheck086 : memberCode (facets 86).members = facetCode 86 := by decide
theorem facetSize086 : (facets 86).members.card = 5 := by decide
theorem facetBasisCovers086 : ∀ j ∈ (facets 86).members, ∃ k : Fin 5, (facets 86).basis k = j := by decide

theorem facetCheck087 : ValidFacet vertices (facets 87) := by decide
theorem facetCodeCheck087 : memberCode (facets 87).members = facetCode 87 := by decide
theorem facetSize087 : (facets 87).members.card = 5 := by decide
theorem facetBasisCovers087 : ∀ j ∈ (facets 87).members, ∃ k : Fin 5, (facets 87).basis k = j := by decide



end Hirsch13.Data
