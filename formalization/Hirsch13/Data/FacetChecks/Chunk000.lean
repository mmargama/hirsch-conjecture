import Hirsch13.Certificates.Check
import Hirsch13.Data.FacetCodes
import Mathlib.Data.Finset.Card

/-! Exact integer certificates for the 18-point seed. -/
set_option maxRecDepth 8192
namespace Hirsch13.Data
open Hirsch13.Certificates

set_option maxHeartbeats 4000000

theorem facetCheck000 : ValidFacet vertices (facets 0) := by decide
theorem facetCodeCheck000 : memberCode (facets 0).members = facetCode 0 := by decide
theorem facetSize000 : (facets 0).members.card = 9 := by decide

theorem facetCheck001 : ValidFacet vertices (facets 1) := by decide
theorem facetCodeCheck001 : memberCode (facets 1).members = facetCode 1 := by decide
theorem facetSize001 : (facets 1).members.card = 5 := by decide
theorem facetBasisCovers001 : ∀ j ∈ (facets 1).members, ∃ k : Fin 5, (facets 1).basis k = j := by decide

theorem facetCheck002 : ValidFacet vertices (facets 2) := by decide
theorem facetCodeCheck002 : memberCode (facets 2).members = facetCode 2 := by decide
theorem facetSize002 : (facets 2).members.card = 5 := by decide
theorem facetBasisCovers002 : ∀ j ∈ (facets 2).members, ∃ k : Fin 5, (facets 2).basis k = j := by decide

theorem facetCheck003 : ValidFacet vertices (facets 3) := by decide
theorem facetCodeCheck003 : memberCode (facets 3).members = facetCode 3 := by decide
theorem facetSize003 : (facets 3).members.card = 5 := by decide
theorem facetBasisCovers003 : ∀ j ∈ (facets 3).members, ∃ k : Fin 5, (facets 3).basis k = j := by decide

theorem facetCheck004 : ValidFacet vertices (facets 4) := by decide
theorem facetCodeCheck004 : memberCode (facets 4).members = facetCode 4 := by decide
theorem facetSize004 : (facets 4).members.card = 5 := by decide
theorem facetBasisCovers004 : ∀ j ∈ (facets 4).members, ∃ k : Fin 5, (facets 4).basis k = j := by decide

theorem facetCheck005 : ValidFacet vertices (facets 5) := by decide
theorem facetCodeCheck005 : memberCode (facets 5).members = facetCode 5 := by decide
theorem facetSize005 : (facets 5).members.card = 5 := by decide
theorem facetBasisCovers005 : ∀ j ∈ (facets 5).members, ∃ k : Fin 5, (facets 5).basis k = j := by decide

theorem facetCheck006 : ValidFacet vertices (facets 6) := by decide
theorem facetCodeCheck006 : memberCode (facets 6).members = facetCode 6 := by decide
theorem facetSize006 : (facets 6).members.card = 5 := by decide
theorem facetBasisCovers006 : ∀ j ∈ (facets 6).members, ∃ k : Fin 5, (facets 6).basis k = j := by decide

theorem facetCheck007 : ValidFacet vertices (facets 7) := by decide
theorem facetCodeCheck007 : memberCode (facets 7).members = facetCode 7 := by decide
theorem facetSize007 : (facets 7).members.card = 5 := by decide
theorem facetBasisCovers007 : ∀ j ∈ (facets 7).members, ∃ k : Fin 5, (facets 7).basis k = j := by decide



end Hirsch13.Data
