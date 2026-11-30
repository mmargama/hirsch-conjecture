import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck064 : ValidFacet vertices (facets 64) := by decide
theorem facetCodeCheck064 : memberCode (facets 64).members = facetCode 64 := by decide
theorem facetSize064 : (facets 64).members.card = 5 := by decide
theorem facetBasisCovers064 : ∀ j ∈ (facets 64).members, ∃ k : Fin 5, (facets 64).basis k = j := by decide

theorem facetCheck065 : ValidFacet vertices (facets 65) := by decide
theorem facetCodeCheck065 : memberCode (facets 65).members = facetCode 65 := by decide
theorem facetSize065 : (facets 65).members.card = 5 := by decide
theorem facetBasisCovers065 : ∀ j ∈ (facets 65).members, ∃ k : Fin 5, (facets 65).basis k = j := by decide

theorem facetCheck066 : ValidFacet vertices (facets 66) := by decide
theorem facetCodeCheck066 : memberCode (facets 66).members = facetCode 66 := by decide
theorem facetSize066 : (facets 66).members.card = 5 := by decide
theorem facetBasisCovers066 : ∀ j ∈ (facets 66).members, ∃ k : Fin 5, (facets 66).basis k = j := by decide

theorem facetCheck067 : ValidFacet vertices (facets 67) := by decide
theorem facetCodeCheck067 : memberCode (facets 67).members = facetCode 67 := by decide
theorem facetSize067 : (facets 67).members.card = 5 := by decide
theorem facetBasisCovers067 : ∀ j ∈ (facets 67).members, ∃ k : Fin 5, (facets 67).basis k = j := by decide

theorem facetCheck068 : ValidFacet vertices (facets 68) := by decide
theorem facetCodeCheck068 : memberCode (facets 68).members = facetCode 68 := by decide
theorem facetSize068 : (facets 68).members.card = 5 := by decide
theorem facetBasisCovers068 : ∀ j ∈ (facets 68).members, ∃ k : Fin 5, (facets 68).basis k = j := by decide

theorem facetCheck069 : ValidFacet vertices (facets 69) := by decide
theorem facetCodeCheck069 : memberCode (facets 69).members = facetCode 69 := by decide
theorem facetSize069 : (facets 69).members.card = 5 := by decide
theorem facetBasisCovers069 : ∀ j ∈ (facets 69).members, ∃ k : Fin 5, (facets 69).basis k = j := by decide

theorem facetCheck070 : ValidFacet vertices (facets 70) := by decide
theorem facetCodeCheck070 : memberCode (facets 70).members = facetCode 70 := by decide
theorem facetSize070 : (facets 70).members.card = 5 := by decide
theorem facetBasisCovers070 : ∀ j ∈ (facets 70).members, ∃ k : Fin 5, (facets 70).basis k = j := by decide

theorem facetCheck071 : ValidFacet vertices (facets 71) := by decide
theorem facetCodeCheck071 : memberCode (facets 71).members = facetCode 71 := by decide
theorem facetSize071 : (facets 71).members.card = 5 := by decide
theorem facetBasisCovers071 : ∀ j ∈ (facets 71).members, ∃ k : Fin 5, (facets 71).basis k = j := by decide



end Hirsch13.Data
