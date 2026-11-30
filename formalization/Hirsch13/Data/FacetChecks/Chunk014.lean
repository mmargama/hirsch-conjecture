import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck112 : ValidFacet vertices (facets 112) := by decide
theorem facetCodeCheck112 : memberCode (facets 112).members = facetCode 112 := by decide
theorem facetSize112 : (facets 112).members.card = 5 := by decide
theorem facetBasisCovers112 : ∀ j ∈ (facets 112).members, ∃ k : Fin 5, (facets 112).basis k = j := by decide

theorem facetCheck113 : ValidFacet vertices (facets 113) := by decide
theorem facetCodeCheck113 : memberCode (facets 113).members = facetCode 113 := by decide
theorem facetSize113 : (facets 113).members.card = 5 := by decide
theorem facetBasisCovers113 : ∀ j ∈ (facets 113).members, ∃ k : Fin 5, (facets 113).basis k = j := by decide

theorem facetCheck114 : ValidFacet vertices (facets 114) := by decide
theorem facetCodeCheck114 : memberCode (facets 114).members = facetCode 114 := by decide
theorem facetSize114 : (facets 114).members.card = 5 := by decide
theorem facetBasisCovers114 : ∀ j ∈ (facets 114).members, ∃ k : Fin 5, (facets 114).basis k = j := by decide

theorem facetCheck115 : ValidFacet vertices (facets 115) := by decide
theorem facetCodeCheck115 : memberCode (facets 115).members = facetCode 115 := by decide
theorem facetSize115 : (facets 115).members.card = 5 := by decide
theorem facetBasisCovers115 : ∀ j ∈ (facets 115).members, ∃ k : Fin 5, (facets 115).basis k = j := by decide

theorem facetCheck116 : ValidFacet vertices (facets 116) := by decide
theorem facetCodeCheck116 : memberCode (facets 116).members = facetCode 116 := by decide
theorem facetSize116 : (facets 116).members.card = 5 := by decide
theorem facetBasisCovers116 : ∀ j ∈ (facets 116).members, ∃ k : Fin 5, (facets 116).basis k = j := by decide

theorem facetCheck117 : ValidFacet vertices (facets 117) := by decide
theorem facetCodeCheck117 : memberCode (facets 117).members = facetCode 117 := by decide
theorem facetSize117 : (facets 117).members.card = 5 := by decide
theorem facetBasisCovers117 : ∀ j ∈ (facets 117).members, ∃ k : Fin 5, (facets 117).basis k = j := by decide

theorem facetCheck118 : ValidFacet vertices (facets 118) := by decide
theorem facetCodeCheck118 : memberCode (facets 118).members = facetCode 118 := by decide
theorem facetSize118 : (facets 118).members.card = 5 := by decide
theorem facetBasisCovers118 : ∀ j ∈ (facets 118).members, ∃ k : Fin 5, (facets 118).basis k = j := by decide

theorem facetCheck119 : ValidFacet vertices (facets 119) := by decide
theorem facetCodeCheck119 : memberCode (facets 119).members = facetCode 119 := by decide
theorem facetSize119 : (facets 119).members.card = 5 := by decide
theorem facetBasisCovers119 : ∀ j ∈ (facets 119).members, ∃ k : Fin 5, (facets 119).basis k = j := by decide



end Hirsch13.Data
