import Hirsch13.ListedFacets
import Hirsch13.Certificates.FiveCaseSoundness
import Hirsch13.Data.CompletenessChecks

noncomputable section
namespace Hirsch13
open Geometry Certificates

theorem checked_increasing_tuple (p : Fin 5 → Fin 18) (hp : StrictMono p) :
    ∃ w, ValidFiveCase Data.vertices Data.facets p w := by
  obtain ⟨w, hw⟩ := Data.all_increasing_five_cases
    (p 0) (p 1) (hp (by decide)) (p 2) (hp (by decide))
    (p 3) (hp (by decide)) (p 4) (hp (by decide))
  have he : ![p 0, p 1, p 2, p 3, p 4] = p := by
    ext i
    fin_cases i <;> rfl
  rw [he] at hw
  exact ⟨w, hw⟩

theorem checked_five_subset_cases : ∀ s : Finset (Fin 18), ∀ h : s ∈ fiveSubsets,
    ∃ w, ValidFiveCase Data.vertices Data.facets
      (s.orderEmbOfFin ((mem_fiveSubsets_iff s).mp h)) w := by
  intro s h
  exact checked_increasing_tuple _ (s.orderEmbOfFin _).strictMono

theorem facet_catalogue_complete (F : seed.Facet) :
    ∃ i, F.val = (listedFacet i).val :=
  facet_catalogue_complete_of_cases Data.vertices Data.facets Data.all_facets_valid
    seed_fullDimensional (cases_of_fiveSubsets _ _ checked_five_subset_cases) F

theorem listedFacet_surjective : Function.Surjective listedFacet := by
  intro F
  obtain ⟨i, hi⟩ := facet_catalogue_complete F
  exact ⟨i, Subtype.ext hi.symm⟩

def geometricFacetEquiv : Fin 164 ≃ seed.Facet :=
  Equiv.ofBijective listedFacet ⟨listedFacet_injective, listedFacet_surjective⟩

theorem seed_facet_count : Nat.card seed.Facet = 164 := by
  simpa using (Nat.card_congr geometricFacetEquiv).symm

end Hirsch13
