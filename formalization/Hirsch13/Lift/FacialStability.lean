import Hirsch13.Lift.Pushing
import Hirsch13.Geometry.FacetExtension
import Mathlib.Data.Fintype.Powerset

open scoped Topology
noncomputable section
namespace Hirsch13.Lift

/-- The indicated old indices lie on one nonzero supporting hyperplane. -/
def SupportedIndices {d : ℕ} {ι : Type*} (p : ι → Vec d) (I : Finset ι) : Prop :=
  ∃ f : Vec d →L[ℝ] ℝ, f ≠ 0 ∧ ∃ c : ℝ,
    (∀ j, f (p j) ≤ c) ∧ ∀ i ∈ I, f (p i) = c

theorem supportedIndices_iff_unit {d : ℕ} {ι : Type*} (p : ι → Vec d) (I : Finset ι)
    (i₀ : ι) (hi₀ : i₀ ∈ I) :
    SupportedIndices p I ↔
      ∃ f : Vec d →L[ℝ] ℝ, f ∈ Metric.sphere 0 1 ∧
        (∀ j, f (p j) ≤ f (p i₀)) ∧ ∀ i ∈ I, f (p i) = f (p i₀) := by
  constructor
  · rintro ⟨f, hf, c, hb, he⟩
    let k : ℝ := ‖f‖⁻¹
    have hk : 0 < k := inv_pos.mpr (norm_pos_iff.mpr hf)
    refine ⟨k • f, ?_, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hk.le]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)
    · intro j
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, he i₀ hi₀]
      exact mul_le_mul_of_nonneg_left (hb j) hk.le
    · intro i hi
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, he i hi, he i₀ hi₀]
  · rintro ⟨f, hf, hb, he⟩
    refine ⟨f, ?_, f (p i₀), hb, he⟩
    intro hz
    simpa [hz] using hf

/-- For continuously moving finite points, support of a fixed nonempty index
set is a closed condition. Compactness is applied to normalised supporting
functionals, not to an assumed finite catalogue of facets. -/
theorem isClosed_supported_times {d : ℕ} {ι : Type*} (p : ℝ → ι → Vec d)
    (hp : ∀ i, Continuous (fun t => p t i)) (I : Finset ι) (hI : I.Nonempty) :
    IsClosed {t : ℝ | SupportedIndices (p t) I} := by
  obtain ⟨i₀, hi₀⟩ := hI
  let N := {f : Vec d →L[ℝ] ℝ // f ∈ Metric.sphere 0 1}
  letI : CompactSpace N := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let C : Set (ℝ × N) := {z | (∀ j, z.2.val (p z.1 j) ≤ z.2.val (p z.1 i₀)) ∧
    ∀ i ∈ I, z.2.val (p z.1 i) = z.2.val (p z.1 i₀)}
  have hval (i : ι) : Continuous (fun z : ℝ × N => z.2.val (p z.1 i)) :=
    (continuous_subtype_val.comp continuous_snd).clm_apply ((hp i).comp continuous_fst)
  have hC : IsClosed C := by
    change IsClosed ({z : ℝ × N | ∀ j, z.2.val (p z.1 j) ≤ z.2.val (p z.1 i₀)} ∩
      {z : ℝ × N | ∀ i ∈ I, z.2.val (p z.1 i) = z.2.val (p z.1 i₀)})
    apply IsClosed.inter
    · simp only [Set.setOf_forall]
      exact isClosed_iInter (fun j => isClosed_le (hval j) (hval i₀))
    · simp only [Set.setOf_forall]
      exact isClosed_iInter (fun i => isClosed_iInter
        (fun _ : i ∈ I => isClosed_eq (hval i) (hval i₀)))
  have heq : {t : ℝ | SupportedIndices (p t) I} = Prod.fst '' C := by
    ext t
    rw [Set.mem_setOf_eq, supportedIndices_iff_unit (p t) I i₀ hi₀]
    constructor
    · rintro ⟨f, hf, hb, he⟩
      exact ⟨(t, ⟨f, hf⟩), ⟨hb, he⟩, rfl⟩
    · rintro ⟨⟨s, f⟩, hC, rfl⟩
      exact ⟨f.val, f.property, hC.1, hC.2⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace C hC

/-- For a sufficiently small perturbation, every supported nonempty new
index set was already supported in the old configuration. -/
theorem supported_indices_refine_locally {d : ℕ} {ι : Type*} [Finite ι]
    (p : ℝ → ι → Vec d) (hp : ∀ i, Continuous (fun t => p t i)) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ I : Finset ι, I.Nonempty →
      SupportedIndices (p t) I → SupportedIndices (p 0) I := by
  classical
  letI := Fintype.ofFinite ι
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ I : Finset ι, I.Nonempty →
      SupportedIndices (p t) I → SupportedIndices (p 0) I := by
    apply Filter.eventually_all.mpr
    intro I
    by_cases hI : I.Nonempty
    · by_cases hs : SupportedIndices (p 0) I
      · exact Filter.Eventually.of_forall (fun t _ _ => hs)
      · have hclosed := isClosed_supported_times p hp I hI
        have hh : ∀ᶠ t in 𝓝 (0 : ℝ), ¬SupportedIndices (p t) I := hclosed.isOpen_compl.mem_nhds hs
        exact hh.mono (fun t ht _ htI => (ht htI).elim)
    · exact Filter.Eventually.of_forall (fun t hi _ => (hI hi).elim)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨ε, hε, fun t ht => hball (by simpa [Real.dist_eq] using ht)⟩

end Hirsch13.Lift
