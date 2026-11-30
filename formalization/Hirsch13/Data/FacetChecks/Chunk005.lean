import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck040 : ValidFacet vertices (facets 40) := by decide
theorem facetCodeCheck040 : memberCode (facets 40).members = facetCode 40 := by decide
theorem facetSize040 : (facets 40).members.card = 5 := by decide
theorem facetBasisCovers040 : ∀ j ∈ (facets 40).members, ∃ k : Fin 5, (facets 40).basis k = j := by decide

theorem facetCheck041 : ValidFacet vertices (facets 41) := by decide
theorem facetCodeCheck041 : memberCode (facets 41).members = facetCode 41 := by decide
theorem facetSize041 : (facets 41).members.card = 5 := by decide
theorem facetBasisCovers041 : ∀ j ∈ (facets 41).members, ∃ k : Fin 5, (facets 41).basis k = j := by decide

theorem facetCheck042 : ValidFacet vertices (facets 42) := by decide
theorem facetCodeCheck042 : memberCode (facets 42).members = facetCode 42 := by decide
theorem facetSize042 : (facets 42).members.card = 5 := by decide
theorem facetBasisCovers042 : ∀ j ∈ (facets 42).members, ∃ k : Fin 5, (facets 42).basis k = j := by decide

theorem facetCheck043 : ValidFacet vertices (facets 43) := by decide
theorem facetCodeCheck043 : memberCode (facets 43).members = facetCode 43 := by decide
theorem facetSize043 : (facets 43).members.card = 5 := by decide
theorem facetBasisCovers043 : ∀ j ∈ (facets 43).members, ∃ k : Fin 5, (facets 43).basis k = j := by decide

theorem facetCheck044 : ValidFacet vertices (facets 44) := by decide
theorem facetCodeCheck044 : memberCode (facets 44).members = facetCode 44 := by decide
theorem facetSize044 : (facets 44).members.card = 5 := by decide
theorem facetBasisCovers044 : ∀ j ∈ (facets 44).members, ∃ k : Fin 5, (facets 44).basis k = j := by decide

theorem facetCheck045 : ValidFacet vertices (facets 45) := by decide
theorem facetCodeCheck045 : memberCode (facets 45).members = facetCode 45 := by decide
theorem facetSize045 : (facets 45).members.card = 5 := by decide
theorem facetBasisCovers045 : ∀ j ∈ (facets 45).members, ∃ k : Fin 5, (facets 45).basis k = j := by decide

theorem facetCheck046 : ValidFacet vertices (facets 46) := by decide
theorem facetCodeCheck046 : memberCode (facets 46).members = facetCode 46 := by decide
theorem facetSize046 : (facets 46).members.card = 5 := by decide
theorem facetBasisCovers046 : ∀ j ∈ (facets 46).members, ∃ k : Fin 5, (facets 46).basis k = j := by decide

theorem facetCheck047 : ValidFacet vertices (facets 47) := by decide
theorem facetCodeCheck047 : memberCode (facets 47).members = facetCode 47 := by decide
theorem facetSize047 : (facets 47).members.card = 5 := by decide
theorem facetBasisCovers047 : ∀ j ∈ (facets 47).members, ∃ k : Fin 5, (facets 47).basis k = j := by decide



end Hirsch13.Data
