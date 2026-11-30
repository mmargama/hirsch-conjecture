import Hirsch13.Certificates.Check
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

namespace Hirsch13.Certificates

def fiveSubsets : Finset (Finset (Fin 18)) := Finset.univ.powersetCard 5

theorem mem_fiveSubsets_iff (s : Finset (Fin 18)) : s ∈ fiveSubsets ↔ s.card = 5 := by
  simp [fiveSubsets]

theorem fiveSubsets_card : fiveSubsets.card = 8568 := by
  rw [fiveSubsets, Finset.card_powersetCard]
  decide

theorem fiveSubset_has_increasing_enumeration (s : Finset (Fin 18)) (hs : s.card = 5) :
    ∃ p : Fin 5 → Fin 18, StrictMono p ∧ Finset.univ.image p = s :=
  ⟨s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono, s.image_orderEmbOfFin_univ hs⟩

/-- The tuple is supplied by the proved enumeration, not trusted from a record. -/
def ValidFiveCase (V : Vertices) (fs : Fin 164 → FacetCertificate)
    (p : Fin 5 → Fin 18) (w : FiveWitness) : Prop :=
  match w with
  | .covered f => ∀ j, p j ∈ (fs f).members
  | .crossing a c lo hi =>
      (∀ j, intDot a (V (p j)) = c) ∧ intDot a (V lo) < c ∧ c < intDot a (V hi)

instance (V : Vertices) (fs : Fin 164 → FacetCertificate)
    (p : Fin 5 → Fin 18) (w : FiveWitness) : Decidable (ValidFiveCase V fs p w) := by
  cases w <;> unfold ValidFiveCase <;> infer_instance

theorem forall_of_same_image (p q : Fin 5 → Fin 18)
    (he : Finset.univ.image p = Finset.univ.image q) (P : Fin 18 → Prop)
    (h : ∀ j, P (p j)) : ∀ j, P (q j) := by
  intro j
  have hq : q j ∈ Finset.univ.image q := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  rw [← he] at hq
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
  rw [← hi]
  exact h i

theorem validFiveCase_of_same_image (V : Vertices) (fs : Fin 164 → FacetCertificate)
    (p q : Fin 5 → Fin 18) (w : FiveWitness)
    (he : Finset.univ.image p = Finset.univ.image q) (h : ValidFiveCase V fs p w) :
    ValidFiveCase V fs q w := by
  cases w with
  | covered i => exact forall_of_same_image p q he (fun k => k ∈ (fs i).members) h
  | crossing a c lo hi =>
    exact ⟨forall_of_same_image p q he (fun k => intDot a (V k) = c) h.1, h.2⟩

/-- Checking the actual powerset-card enumeration is sufficient for every
injective tuple, including tuples in a different order. -/
theorem cases_of_fiveSubsets (V : Vertices) (fs : Fin 164 → FacetCertificate)
    (hchecked : ∀ s : Finset (Fin 18), ∀ h : s ∈ fiveSubsets,
      ∃ w, ValidFiveCase V fs (s.orderEmbOfFin ((mem_fiveSubsets_iff s).mp h)) w) :
    ∀ p : Fin 5 → Fin 18, Function.Injective p → ∃ w, ValidFiveCase V fs p w := by
  intro p hp
  let s := Finset.univ.image p
  have hc : s.card = 5 := by
    rw [Finset.card_image_of_injective _ hp]
    rfl
  have hm := (mem_fiveSubsets_iff s).mpr hc
  obtain ⟨w, hw⟩ := hchecked s hm
  refine ⟨w, validFiveCase_of_same_image V fs _ p w ?_ hw⟩
  exact s.image_orderEmbOfFin_univ ((mem_fiveSubsets_iff s).mp hm)

end Hirsch13.Certificates
