import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck128 : ValidFacet vertices (facets 128) := by decide
theorem facetCodeCheck128 : memberCode (facets 128).members = facetCode 128 := by decide
theorem facetSize128 : (facets 128).members.card = 5 := by decide
theorem facetBasisCovers128 : ∀ j ∈ (facets 128).members, ∃ k : Fin 5, (facets 128).basis k = j := by decide

theorem facetCheck129 : ValidFacet vertices (facets 129) := by decide
theorem facetCodeCheck129 : memberCode (facets 129).members = facetCode 129 := by decide
theorem facetSize129 : (facets 129).members.card = 5 := by decide
theorem facetBasisCovers129 : ∀ j ∈ (facets 129).members, ∃ k : Fin 5, (facets 129).basis k = j := by decide

theorem facetCheck130 : ValidFacet vertices (facets 130) := by decide
theorem facetCodeCheck130 : memberCode (facets 130).members = facetCode 130 := by decide
theorem facetSize130 : (facets 130).members.card = 5 := by decide
theorem facetBasisCovers130 : ∀ j ∈ (facets 130).members, ∃ k : Fin 5, (facets 130).basis k = j := by decide

theorem facetCheck131 : ValidFacet vertices (facets 131) := by decide
theorem facetCodeCheck131 : memberCode (facets 131).members = facetCode 131 := by decide
theorem facetSize131 : (facets 131).members.card = 5 := by decide
theorem facetBasisCovers131 : ∀ j ∈ (facets 131).members, ∃ k : Fin 5, (facets 131).basis k = j := by decide

theorem facetCheck132 : ValidFacet vertices (facets 132) := by decide
theorem facetCodeCheck132 : memberCode (facets 132).members = facetCode 132 := by decide
theorem facetSize132 : (facets 132).members.card = 5 := by decide
theorem facetBasisCovers132 : ∀ j ∈ (facets 132).members, ∃ k : Fin 5, (facets 132).basis k = j := by decide

theorem facetCheck133 : ValidFacet vertices (facets 133) := by decide
theorem facetCodeCheck133 : memberCode (facets 133).members = facetCode 133 := by decide
theorem facetSize133 : (facets 133).members.card = 5 := by decide
theorem facetBasisCovers133 : ∀ j ∈ (facets 133).members, ∃ k : Fin 5, (facets 133).basis k = j := by decide

theorem facetCheck134 : ValidFacet vertices (facets 134) := by decide
theorem facetCodeCheck134 : memberCode (facets 134).members = facetCode 134 := by decide
theorem facetSize134 : (facets 134).members.card = 5 := by decide
theorem facetBasisCovers134 : ∀ j ∈ (facets 134).members, ∃ k : Fin 5, (facets 134).basis k = j := by decide

theorem facetCheck135 : ValidFacet vertices (facets 135) := by decide
theorem facetCodeCheck135 : memberCode (facets 135).members = facetCode 135 := by decide
theorem facetSize135 : (facets 135).members.card = 5 := by decide
theorem facetBasisCovers135 : ∀ j ∈ (facets 135).members, ∃ k : Fin 5, (facets 135).basis k = j := by decide



end Hirsch13.Data
