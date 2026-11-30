import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck144 : ValidFacet vertices (facets 144) := by decide
theorem facetCodeCheck144 : memberCode (facets 144).members = facetCode 144 := by decide
theorem facetSize144 : (facets 144).members.card = 5 := by decide
theorem facetBasisCovers144 : ∀ j ∈ (facets 144).members, ∃ k : Fin 5, (facets 144).basis k = j := by decide

theorem facetCheck145 : ValidFacet vertices (facets 145) := by decide
theorem facetCodeCheck145 : memberCode (facets 145).members = facetCode 145 := by decide
theorem facetSize145 : (facets 145).members.card = 5 := by decide
theorem facetBasisCovers145 : ∀ j ∈ (facets 145).members, ∃ k : Fin 5, (facets 145).basis k = j := by decide

theorem facetCheck146 : ValidFacet vertices (facets 146) := by decide
theorem facetCodeCheck146 : memberCode (facets 146).members = facetCode 146 := by decide
theorem facetSize146 : (facets 146).members.card = 5 := by decide
theorem facetBasisCovers146 : ∀ j ∈ (facets 146).members, ∃ k : Fin 5, (facets 146).basis k = j := by decide

theorem facetCheck147 : ValidFacet vertices (facets 147) := by decide
theorem facetCodeCheck147 : memberCode (facets 147).members = facetCode 147 := by decide
theorem facetSize147 : (facets 147).members.card = 5 := by decide
theorem facetBasisCovers147 : ∀ j ∈ (facets 147).members, ∃ k : Fin 5, (facets 147).basis k = j := by decide

theorem facetCheck148 : ValidFacet vertices (facets 148) := by decide
theorem facetCodeCheck148 : memberCode (facets 148).members = facetCode 148 := by decide
theorem facetSize148 : (facets 148).members.card = 5 := by decide
theorem facetBasisCovers148 : ∀ j ∈ (facets 148).members, ∃ k : Fin 5, (facets 148).basis k = j := by decide

theorem facetCheck149 : ValidFacet vertices (facets 149) := by decide
theorem facetCodeCheck149 : memberCode (facets 149).members = facetCode 149 := by decide
theorem facetSize149 : (facets 149).members.card = 5 := by decide
theorem facetBasisCovers149 : ∀ j ∈ (facets 149).members, ∃ k : Fin 5, (facets 149).basis k = j := by decide

theorem facetCheck150 : ValidFacet vertices (facets 150) := by decide
theorem facetCodeCheck150 : memberCode (facets 150).members = facetCode 150 := by decide
theorem facetSize150 : (facets 150).members.card = 5 := by decide
theorem facetBasisCovers150 : ∀ j ∈ (facets 150).members, ∃ k : Fin 5, (facets 150).basis k = j := by decide

theorem facetCheck151 : ValidFacet vertices (facets 151) := by decide
theorem facetCodeCheck151 : memberCode (facets 151).members = facetCode 151 := by decide
theorem facetSize151 : (facets 151).members.card = 5 := by decide
theorem facetBasisCovers151 : ∀ j ∈ (facets 151).members, ∃ k : Fin 5, (facets 151).basis k = j := by decide



end Hirsch13.Data
