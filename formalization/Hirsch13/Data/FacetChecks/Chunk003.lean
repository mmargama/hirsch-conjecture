import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck024 : ValidFacet vertices (facets 24) := by decide
theorem facetCodeCheck024 : memberCode (facets 24).members = facetCode 24 := by decide
theorem facetSize024 : (facets 24).members.card = 5 := by decide
theorem facetBasisCovers024 : ∀ j ∈ (facets 24).members, ∃ k : Fin 5, (facets 24).basis k = j := by decide

theorem facetCheck025 : ValidFacet vertices (facets 25) := by decide
theorem facetCodeCheck025 : memberCode (facets 25).members = facetCode 25 := by decide
theorem facetSize025 : (facets 25).members.card = 5 := by decide
theorem facetBasisCovers025 : ∀ j ∈ (facets 25).members, ∃ k : Fin 5, (facets 25).basis k = j := by decide

theorem facetCheck026 : ValidFacet vertices (facets 26) := by decide
theorem facetCodeCheck026 : memberCode (facets 26).members = facetCode 26 := by decide
theorem facetSize026 : (facets 26).members.card = 5 := by decide
theorem facetBasisCovers026 : ∀ j ∈ (facets 26).members, ∃ k : Fin 5, (facets 26).basis k = j := by decide

theorem facetCheck027 : ValidFacet vertices (facets 27) := by decide
theorem facetCodeCheck027 : memberCode (facets 27).members = facetCode 27 := by decide
theorem facetSize027 : (facets 27).members.card = 5 := by decide
theorem facetBasisCovers027 : ∀ j ∈ (facets 27).members, ∃ k : Fin 5, (facets 27).basis k = j := by decide

theorem facetCheck028 : ValidFacet vertices (facets 28) := by decide
theorem facetCodeCheck028 : memberCode (facets 28).members = facetCode 28 := by decide
theorem facetSize028 : (facets 28).members.card = 5 := by decide
theorem facetBasisCovers028 : ∀ j ∈ (facets 28).members, ∃ k : Fin 5, (facets 28).basis k = j := by decide

theorem facetCheck029 : ValidFacet vertices (facets 29) := by decide
theorem facetCodeCheck029 : memberCode (facets 29).members = facetCode 29 := by decide
theorem facetSize029 : (facets 29).members.card = 5 := by decide
theorem facetBasisCovers029 : ∀ j ∈ (facets 29).members, ∃ k : Fin 5, (facets 29).basis k = j := by decide

theorem facetCheck030 : ValidFacet vertices (facets 30) := by decide
theorem facetCodeCheck030 : memberCode (facets 30).members = facetCode 30 := by decide
theorem facetSize030 : (facets 30).members.card = 5 := by decide
theorem facetBasisCovers030 : ∀ j ∈ (facets 30).members, ∃ k : Fin 5, (facets 30).basis k = j := by decide

theorem facetCheck031 : ValidFacet vertices (facets 31) := by decide
theorem facetCodeCheck031 : memberCode (facets 31).members = facetCode 31 := by decide
theorem facetSize031 : (facets 31).members.card = 5 := by decide
theorem facetBasisCovers031 : ∀ j ∈ (facets 31).members, ∃ k : Fin 5, (facets 31).basis k = j := by decide



end Hirsch13.Data
