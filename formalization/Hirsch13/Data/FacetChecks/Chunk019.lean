import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck152 : ValidFacet vertices (facets 152) := by decide
theorem facetCodeCheck152 : memberCode (facets 152).members = facetCode 152 := by decide
theorem facetSize152 : (facets 152).members.card = 5 := by decide
theorem facetBasisCovers152 : ∀ j ∈ (facets 152).members, ∃ k : Fin 5, (facets 152).basis k = j := by decide

theorem facetCheck153 : ValidFacet vertices (facets 153) := by decide
theorem facetCodeCheck153 : memberCode (facets 153).members = facetCode 153 := by decide
theorem facetSize153 : (facets 153).members.card = 5 := by decide
theorem facetBasisCovers153 : ∀ j ∈ (facets 153).members, ∃ k : Fin 5, (facets 153).basis k = j := by decide

theorem facetCheck154 : ValidFacet vertices (facets 154) := by decide
theorem facetCodeCheck154 : memberCode (facets 154).members = facetCode 154 := by decide
theorem facetSize154 : (facets 154).members.card = 5 := by decide
theorem facetBasisCovers154 : ∀ j ∈ (facets 154).members, ∃ k : Fin 5, (facets 154).basis k = j := by decide

theorem facetCheck155 : ValidFacet vertices (facets 155) := by decide
theorem facetCodeCheck155 : memberCode (facets 155).members = facetCode 155 := by decide
theorem facetSize155 : (facets 155).members.card = 5 := by decide
theorem facetBasisCovers155 : ∀ j ∈ (facets 155).members, ∃ k : Fin 5, (facets 155).basis k = j := by decide

theorem facetCheck156 : ValidFacet vertices (facets 156) := by decide
theorem facetCodeCheck156 : memberCode (facets 156).members = facetCode 156 := by decide
theorem facetSize156 : (facets 156).members.card = 5 := by decide
theorem facetBasisCovers156 : ∀ j ∈ (facets 156).members, ∃ k : Fin 5, (facets 156).basis k = j := by decide

theorem facetCheck157 : ValidFacet vertices (facets 157) := by decide
theorem facetCodeCheck157 : memberCode (facets 157).members = facetCode 157 := by decide
theorem facetSize157 : (facets 157).members.card = 5 := by decide
theorem facetBasisCovers157 : ∀ j ∈ (facets 157).members, ∃ k : Fin 5, (facets 157).basis k = j := by decide

theorem facetCheck158 : ValidFacet vertices (facets 158) := by decide
theorem facetCodeCheck158 : memberCode (facets 158).members = facetCode 158 := by decide
theorem facetSize158 : (facets 158).members.card = 5 := by decide
theorem facetBasisCovers158 : ∀ j ∈ (facets 158).members, ∃ k : Fin 5, (facets 158).basis k = j := by decide

theorem facetCheck159 : ValidFacet vertices (facets 159) := by decide
theorem facetCodeCheck159 : memberCode (facets 159).members = facetCode 159 := by decide
theorem facetSize159 : (facets 159).members.card = 5 := by decide
theorem facetBasisCovers159 : ∀ j ∈ (facets 159).members, ∃ k : Fin 5, (facets 159).basis k = j := by decide



end Hirsch13.Data
