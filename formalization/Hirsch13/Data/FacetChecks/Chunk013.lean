import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck104 : ValidFacet vertices (facets 104) := by decide
theorem facetCodeCheck104 : memberCode (facets 104).members = facetCode 104 := by decide
theorem facetSize104 : (facets 104).members.card = 5 := by decide
theorem facetBasisCovers104 : ∀ j ∈ (facets 104).members, ∃ k : Fin 5, (facets 104).basis k = j := by decide

theorem facetCheck105 : ValidFacet vertices (facets 105) := by decide
theorem facetCodeCheck105 : memberCode (facets 105).members = facetCode 105 := by decide
theorem facetSize105 : (facets 105).members.card = 5 := by decide
theorem facetBasisCovers105 : ∀ j ∈ (facets 105).members, ∃ k : Fin 5, (facets 105).basis k = j := by decide

theorem facetCheck106 : ValidFacet vertices (facets 106) := by decide
theorem facetCodeCheck106 : memberCode (facets 106).members = facetCode 106 := by decide
theorem facetSize106 : (facets 106).members.card = 5 := by decide
theorem facetBasisCovers106 : ∀ j ∈ (facets 106).members, ∃ k : Fin 5, (facets 106).basis k = j := by decide

theorem facetCheck107 : ValidFacet vertices (facets 107) := by decide
theorem facetCodeCheck107 : memberCode (facets 107).members = facetCode 107 := by decide
theorem facetSize107 : (facets 107).members.card = 5 := by decide
theorem facetBasisCovers107 : ∀ j ∈ (facets 107).members, ∃ k : Fin 5, (facets 107).basis k = j := by decide

theorem facetCheck108 : ValidFacet vertices (facets 108) := by decide
theorem facetCodeCheck108 : memberCode (facets 108).members = facetCode 108 := by decide
theorem facetSize108 : (facets 108).members.card = 5 := by decide
theorem facetBasisCovers108 : ∀ j ∈ (facets 108).members, ∃ k : Fin 5, (facets 108).basis k = j := by decide

theorem facetCheck109 : ValidFacet vertices (facets 109) := by decide
theorem facetCodeCheck109 : memberCode (facets 109).members = facetCode 109 := by decide
theorem facetSize109 : (facets 109).members.card = 5 := by decide
theorem facetBasisCovers109 : ∀ j ∈ (facets 109).members, ∃ k : Fin 5, (facets 109).basis k = j := by decide

theorem facetCheck110 : ValidFacet vertices (facets 110) := by decide
theorem facetCodeCheck110 : memberCode (facets 110).members = facetCode 110 := by decide
theorem facetSize110 : (facets 110).members.card = 5 := by decide
theorem facetBasisCovers110 : ∀ j ∈ (facets 110).members, ∃ k : Fin 5, (facets 110).basis k = j := by decide

theorem facetCheck111 : ValidFacet vertices (facets 111) := by decide
theorem facetCodeCheck111 : memberCode (facets 111).members = facetCode 111 := by decide
theorem facetSize111 : (facets 111).members.card = 5 := by decide
theorem facetBasisCovers111 : ∀ j ∈ (facets 111).members, ∃ k : Fin 5, (facets 111).basis k = j := by decide



end Hirsch13.Data
