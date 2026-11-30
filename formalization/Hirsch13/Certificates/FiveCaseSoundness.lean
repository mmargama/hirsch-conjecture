import Hirsch13.Certificates.FiveCases
import Hirsch13.Certificates.Soundness
import Hirsch13.Geometry.FacetEnumeration

noncomputable section
namespace Hirsch13.Certificates
open Geometry

/-- One checked covered/crossing case suffices for an arbitrary real facet
when the selected input points are an affine basis of its hyperplane. -/
theorem fiveCase_sound (V : Vertices) (fs : Fin 164 → FacetCertificate)
    (hfs : ∀ i, ValidFacet V (fs i)) (hfull : (hullOf V).FullDimensional)
    (F : (hullOf V).Facet) (p : Fin 5 → Fin 18)
    (hp : AffineIndependent ℝ (fun j => castPoint (V (p j))))
    (hmem : ∀ j, castPoint (V (p j)) ∈ F.val)
    (w : FiveWitness) (hw : ValidFiveCase V fs p w) :
    ∃ i, F.val = faceOf V (fs i) := by
  obtain ⟨f, hf, c, hbound, hface⟩ := facet_support (hullOf V) hfull F
  have he : ∀ j, f (castPoint (V (p j))) = c := by
    intro j
    have h := hmem j
    rw [hface] at h
    exact h.2
  cases w with
  | covered i =>
    refine ⟨i, ?_⟩
    have hconst : ∀ j, dotLinear (castPoint (fs i).normal) (castPoint (V (p j))) =
        ((fs i).offset : ℝ) := by
      intro j
      change dot (castPoint (fs i).normal) (castPoint (V (p j))) = _
      rw [cast_intDot]
      exact_mod_cast ((hfs i).2.1 (p j)).2.mpr (hw j)
    have hplanes := hyperplanes_eq_of_five_affineIndependent _ hp
      f (dotLinear (castPoint (fs i).normal)) hf
      (dotLinear_ne_zero (castPoint_ne_zero (hfs i).1)) c ((fs i).offset : ℝ) he hconst
    rw [hface, hplanes]
    rfl
  | crossing a d lo hi =>
    rcases hw with ⟨hzero, hlo, hhi⟩
    have han : a ≠ 0 := by
      intro ha
      simp [ha, intDot] at hlo hhi
      omega
    have hconst : ∀ j, dotLinear (castPoint a) (castPoint (V (p j))) = (d : ℝ) := by
      intro j
      change dot (castPoint a) (castPoint (V (p j))) = _
      rw [cast_intDot]
      exact_mod_cast hzero j
    obtain ⟨r, hr, hscale, hd⟩ := defining_functionals_proportional _ hp
      f (dotLinear (castPoint a)) hf (dotLinear_ne_zero (castPoint_ne_zero han))
      c (d : ℝ) he hconst
    have hlow : dotLinear (castPoint a) (castPoint (V lo)) < (d : ℝ) := by
      change dot (castPoint a) (castPoint (V lo)) < _
      rw [cast_intDot]
      exact_mod_cast hlo
    have hhigh : (d : ℝ) < dotLinear (castPoint a) (castPoint (V hi)) := by
      change _ < dot (castPoint a) (castPoint (V hi))
      rw [cast_intDot]
      exact_mod_cast hhi
    have hblo := hbound _ (generator_mem_hull V lo)
    have hbhi := hbound _ (generator_mem_hull V hi)
    have hsl := congrArg (fun g : Vec 5 →ₗ[ℝ] ℝ => g (castPoint (V lo))) hscale
    have hsh := congrArg (fun g : Vec 5 →ₗ[ℝ] ℝ => g (castPoint (V hi))) hscale
    simp only [LinearMap.smul_apply, smul_eq_mul] at hsl hsh
    exfalso
    rcases lt_or_gt_of_ne hr with hn | hp
    · nlinarith
    · nlinarith

theorem facet_has_five_input_indices (V : Vertices) (F : (hullOf V).Facet) :
    ∃ p : Fin 5 → Fin 18,
      AffineIndependent ℝ (fun j => castPoint (V (p j))) ∧
      ∀ j, castPoint (V (p j)) ∈ F.val := by
  classical
  obtain ⟨t, ht, htF, hcard, hind⟩ := facet_has_five_generators (hullOf V) F
  have hex (x : t) : ∃ i : Fin 18, castPoint (V i) = x.val := by
    have hx := ht x.property
    rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let g : t → Fin 18 := fun x => Classical.choose (hex x)
  have hg (x : t) : castPoint (V (g x)) = x.val := Classical.choose_spec (hex x)
  let e : Fin 5 ≃ t := (Finset.equivFinOfCardEq hcard).symm
  refine ⟨fun j => g (e j), ?_, ?_⟩
  · simpa only [hg, Function.comp_apply] using hind.comp_embedding e.toEmbedding
  · intro j
    rw [hg]
    exact htF (e j).property

/-- Abstract completeness: the remaining input is a checked case for every
injective five-tuple, not a premise asserting that the catalogue is complete. -/
theorem facet_catalogue_complete_of_cases (V : Vertices) (fs : Fin 164 → FacetCertificate)
    (hfs : ∀ i, ValidFacet V (fs i)) (hfull : (hullOf V).FullDimensional)
    (hcases : ∀ p : Fin 5 → Fin 18, Function.Injective p →
      ∃ w, ValidFiveCase V fs p w) :
    ∀ F : (hullOf V).Facet, ∃ i, F.val = faceOf V (fs i) := by
  intro F
  obtain ⟨p, hp, hmem⟩ := facet_has_five_input_indices V F
  have hinj : Function.Injective p := by
    intro i j h
    apply hp.injective
    exact congrArg (fun k => castPoint (V k)) h
  obtain ⟨w, hw⟩ := hcases p hinj
  exact fiveCase_sound V fs hfs hfull F p hp hmem w hw

end Hirsch13.Certificates
