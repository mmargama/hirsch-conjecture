import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck160 : ValidFacet vertices (facets 160) := by decide
theorem facetCodeCheck160 : memberCode (facets 160).members = facetCode 160 := by decide
theorem facetSize160 : (facets 160).members.card = 5 := by decide
theorem facetBasisCovers160 : ∀ j ∈ (facets 160).members, ∃ k : Fin 5, (facets 160).basis k = j := by decide

theorem facetCheck161 : ValidFacet vertices (facets 161) := by decide
theorem facetCodeCheck161 : memberCode (facets 161).members = facetCode 161 := by decide
theorem facetSize161 : (facets 161).members.card = 5 := by decide
theorem facetBasisCovers161 : ∀ j ∈ (facets 161).members, ∃ k : Fin 5, (facets 161).basis k = j := by decide

theorem facetCheck162 : ValidFacet vertices (facets 162) := by decide
theorem facetCodeCheck162 : memberCode (facets 162).members = facetCode 162 := by decide
theorem facetSize162 : (facets 162).members.card = 5 := by decide
theorem facetBasisCovers162 : ∀ j ∈ (facets 162).members, ∃ k : Fin 5, (facets 162).basis k = j := by decide

theorem facetCheck163 : ValidFacet vertices (facets 163) := by decide
theorem facetCodeCheck163 : memberCode (facets 163).members = facetCode 163 := by decide
theorem facetSize163 : (facets 163).members.card = 9 := by decide



end Hirsch13.Data
