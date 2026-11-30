import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck048 : ValidFacet vertices (facets 48) := by decide
theorem facetCodeCheck048 : memberCode (facets 48).members = facetCode 48 := by decide
theorem facetSize048 : (facets 48).members.card = 5 := by decide
theorem facetBasisCovers048 : ∀ j ∈ (facets 48).members, ∃ k : Fin 5, (facets 48).basis k = j := by decide

theorem facetCheck049 : ValidFacet vertices (facets 49) := by decide
theorem facetCodeCheck049 : memberCode (facets 49).members = facetCode 49 := by decide
theorem facetSize049 : (facets 49).members.card = 5 := by decide
theorem facetBasisCovers049 : ∀ j ∈ (facets 49).members, ∃ k : Fin 5, (facets 49).basis k = j := by decide

theorem facetCheck050 : ValidFacet vertices (facets 50) := by decide
theorem facetCodeCheck050 : memberCode (facets 50).members = facetCode 50 := by decide
theorem facetSize050 : (facets 50).members.card = 5 := by decide
theorem facetBasisCovers050 : ∀ j ∈ (facets 50).members, ∃ k : Fin 5, (facets 50).basis k = j := by decide

theorem facetCheck051 : ValidFacet vertices (facets 51) := by decide
theorem facetCodeCheck051 : memberCode (facets 51).members = facetCode 51 := by decide
theorem facetSize051 : (facets 51).members.card = 5 := by decide
theorem facetBasisCovers051 : ∀ j ∈ (facets 51).members, ∃ k : Fin 5, (facets 51).basis k = j := by decide

theorem facetCheck052 : ValidFacet vertices (facets 52) := by decide
theorem facetCodeCheck052 : memberCode (facets 52).members = facetCode 52 := by decide
theorem facetSize052 : (facets 52).members.card = 5 := by decide
theorem facetBasisCovers052 : ∀ j ∈ (facets 52).members, ∃ k : Fin 5, (facets 52).basis k = j := by decide

theorem facetCheck053 : ValidFacet vertices (facets 53) := by decide
theorem facetCodeCheck053 : memberCode (facets 53).members = facetCode 53 := by decide
theorem facetSize053 : (facets 53).members.card = 5 := by decide
theorem facetBasisCovers053 : ∀ j ∈ (facets 53).members, ∃ k : Fin 5, (facets 53).basis k = j := by decide

theorem facetCheck054 : ValidFacet vertices (facets 54) := by decide
theorem facetCodeCheck054 : memberCode (facets 54).members = facetCode 54 := by decide
theorem facetSize054 : (facets 54).members.card = 5 := by decide
theorem facetBasisCovers054 : ∀ j ∈ (facets 54).members, ∃ k : Fin 5, (facets 54).basis k = j := by decide

theorem facetCheck055 : ValidFacet vertices (facets 55) := by decide
theorem facetCodeCheck055 : memberCode (facets 55).members = facetCode 55 := by decide
theorem facetSize055 : (facets 55).members.card = 5 := by decide
theorem facetBasisCovers055 : ∀ j ∈ (facets 55).members, ∃ k : Fin 5, (facets 55).basis k = j := by decide



end Hirsch13.Data
