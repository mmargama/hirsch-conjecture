import Hirsch13.Lift.Perturbation
import Mathlib.Topology.Algebra.AffineSubspace

open scoped Topology
namespace Hirsch13.Lift

/-- A finite family of closed affine flats not containing the original point
is avoided throughout one positive-radius ball. -/
theorem finite_affine_flat_avoidance_radius {d : ℕ} {ι : Type*} [Finite ι]
    (v : Vec d) (S : ι → AffineSubspace ℝ (Vec d)) :
    ∃ r > 0, ∀ x : Vec d, dist x v < r → ∀ i, v ∉ S i → x ∉ S i := by
  have he : ∀ᶠ x in 𝓝 v, ∀ i, v ∉ S i → x ∉ S i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hv : v ∈ S i
    · exact Filter.Eventually.of_forall (fun x hn => (hn hv).elim)
    · have hc : IsClosed (S i : Set (Vec d)) :=
        (S i).isClosed_direction_iff.mp (S i).direction.closed_of_finiteDimensional
      have hh : ∀ᶠ x in 𝓝 v, x ∉ S i := hc.isOpen_compl.mem_nhds hv
      exact hh.mono (fun x hx _ => hx)
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨r, hr, fun x hx => hh hx⟩

/-- Control every affine flat spanned by old stored points. This includes
all vertex-spanned hyperplanes occurring in the pushing condition. -/
theorem old_spanned_flats_avoidance_radius {d : ℕ} (P : Polytope d) (v : Vec d) :
    ∃ r > 0, ∀ x : Vec d, dist x v < r → ∀ s : Finset (Vec d), s ⊆ P.generators →
      v ∉ affineSpan ℝ (s : Set (Vec d)) → x ∉ affineSpan ℝ (s : Set (Vec d)) := by
  classical
  obtain ⟨r, hr, hh⟩ := finite_affine_flat_avoidance_radius v
    (fun s : {s : Finset (Vec d) // s ∈ P.generators.powerset} => affineSpan ℝ (s.val : Set (Vec d)))
  exact ⟨r, hr, fun x hx s hs => hh x hx ⟨s, Finset.mem_powerset.mpr hs⟩⟩

theorem segment_avoids_old_spanned_flats {d : ℕ} (P : Polytope d) (v : Vec d) :
    ∃ r > 0, ∀ w : Vec d, dist w v < r → ∀ z ∈ segment ℝ v w,
      ∀ s : Finset (Vec d), s ⊆ P.generators →
        v ∉ affineSpan ℝ (s : Set (Vec d)) → z ∉ affineSpan ℝ (s : Set (Vec d)) := by
  obtain ⟨r, hr, hh⟩ := old_spanned_flats_avoidance_radius P v
  refine ⟨r, hr, ?_⟩
  intro w hw z hz s hs hv
  apply hh z _ s hs hv
  exact (convex_ball v r).segment_subset (by simpa using hr) hw hz

end Hirsch13.Lift
