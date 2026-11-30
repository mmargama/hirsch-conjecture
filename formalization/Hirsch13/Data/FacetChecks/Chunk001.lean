import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck008 : ValidFacet vertices (facets 8) := by decide
theorem facetCodeCheck008 : memberCode (facets 8).members = facetCode 8 := by decide
theorem facetSize008 : (facets 8).members.card = 5 := by decide
theorem facetBasisCovers008 : ∀ j ∈ (facets 8).members, ∃ k : Fin 5, (facets 8).basis k = j := by decide

theorem facetCheck009 : ValidFacet vertices (facets 9) := by decide
theorem facetCodeCheck009 : memberCode (facets 9).members = facetCode 9 := by decide
theorem facetSize009 : (facets 9).members.card = 5 := by decide
theorem facetBasisCovers009 : ∀ j ∈ (facets 9).members, ∃ k : Fin 5, (facets 9).basis k = j := by decide

theorem facetCheck010 : ValidFacet vertices (facets 10) := by decide
theorem facetCodeCheck010 : memberCode (facets 10).members = facetCode 10 := by decide
theorem facetSize010 : (facets 10).members.card = 5 := by decide
theorem facetBasisCovers010 : ∀ j ∈ (facets 10).members, ∃ k : Fin 5, (facets 10).basis k = j := by decide

theorem facetCheck011 : ValidFacet vertices (facets 11) := by decide
theorem facetCodeCheck011 : memberCode (facets 11).members = facetCode 11 := by decide
theorem facetSize011 : (facets 11).members.card = 5 := by decide
theorem facetBasisCovers011 : ∀ j ∈ (facets 11).members, ∃ k : Fin 5, (facets 11).basis k = j := by decide

theorem facetCheck012 : ValidFacet vertices (facets 12) := by decide
theorem facetCodeCheck012 : memberCode (facets 12).members = facetCode 12 := by decide
theorem facetSize012 : (facets 12).members.card = 5 := by decide
theorem facetBasisCovers012 : ∀ j ∈ (facets 12).members, ∃ k : Fin 5, (facets 12).basis k = j := by decide

theorem facetCheck013 : ValidFacet vertices (facets 13) := by decide
theorem facetCodeCheck013 : memberCode (facets 13).members = facetCode 13 := by decide
theorem facetSize013 : (facets 13).members.card = 5 := by decide
theorem facetBasisCovers013 : ∀ j ∈ (facets 13).members, ∃ k : Fin 5, (facets 13).basis k = j := by decide

theorem facetCheck014 : ValidFacet vertices (facets 14) := by decide
theorem facetCodeCheck014 : memberCode (facets 14).members = facetCode 14 := by decide
theorem facetSize014 : (facets 14).members.card = 5 := by decide
theorem facetBasisCovers014 : ∀ j ∈ (facets 14).members, ∃ k : Fin 5, (facets 14).basis k = j := by decide

theorem facetCheck015 : ValidFacet vertices (facets 15) := by decide
theorem facetCodeCheck015 : memberCode (facets 15).members = facetCode 15 := by decide
theorem facetSize015 : (facets 15).members.card = 5 := by decide
theorem facetBasisCovers015 : ∀ j ∈ (facets 15).members, ∃ k : Fin 5, (facets 15).basis k = j := by decide



end Hirsch13.Data
