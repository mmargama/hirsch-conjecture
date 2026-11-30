import Hirsch13.Geometry.Definitions
import Mathlib.Analysis.Convex.Gauge

noncomputable section
open Filter
open scoped Topology
namespace Hirsch13.Geometry

/-- Radial normalisation lands on the actual topological boundary. -/
theorem radial_mem_frontier {d : ℕ} (K : Set (Vec d)) (hK : Convex ℝ K)
    (h0 : K ∈ 𝓝 0) (hb : Bornology.IsBounded K) (x : Vec d) (hx : x ≠ 0) :
    (gauge K x)⁻¹ • x ∈ frontier K := by
  have hg : 0 < gauge K x :=
    (gauge_pos (absorbent_nhds_zero h0) (NormedSpace.isVonNBounded_of_isBounded ℝ hb)).mpr hx
  apply (gauge_eq_one_iff_mem_frontier hK h0).mp
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg.le), smul_eq_mul, inv_mul_cancel₀ hg.ne']

theorem continuousOn_radial {d : ℕ} (K : Set (Vec d)) (hK : Convex ℝ K)
    (h0 : K ∈ 𝓝 0) (hb : Bornology.IsBounded K) (s : Set (Vec d))
    (hs : ∀ x ∈ s, x ≠ 0) : ContinuousOn (fun x => (gauge K x)⁻¹ • x) s := by
  apply ContinuousOn.smul _ continuousOn_id
  apply (continuous_gauge hK h0).continuousOn.inv₀
  intro x hx
  exact ((gauge_pos (absorbent_nhds_zero h0)
    (NormedSpace.isVonNBounded_of_isBounded ℝ hb)).mpr (hs x hx)).ne'

theorem radial_fixes_frontier {d : ℕ} (K : Set (Vec d)) (hK : Convex ℝ K)
    (h0 : K ∈ 𝓝 0) (x : Vec d) (hx : x ∈ frontier K) :
    (gauge K x)⁻¹ • x = x := by
  rw [(gauge_eq_one_iff_mem_frontier hK h0).mpr hx, inv_one, one_smul]

/-- A connected route avoiding zero can be projected to the boundary. Linear
subspaces avoided by the route remain avoided by its radial image. -/
theorem radial_preconnected_route {d : ℕ} {ι : Type*}
    (K : Set (Vec d)) (hK : Convex ℝ K) (h0 : K ∈ 𝓝 0) (hb : Bornology.IsBounded K)
    (S : ι → Submodule ℝ (Vec d)) (s : Set (Vec d)) (hs : IsPreconnected s)
    (hs0 : ∀ z ∈ s, z ≠ 0) (havoid : ∀ z ∈ s, ∀ i, z ∉ S i)
    (x y : Vec d) (hx : x ∈ frontier K) (hy : y ∈ frontier K)
    (hxs : x ∈ s) (hys : y ∈ s) :
    ∃ t : Set (Vec d), IsPreconnected t ∧ t ⊆ frontier K ∧ x ∈ t ∧ y ∈ t ∧
      ∀ z ∈ t, ∀ i, z ∉ S i := by
  let f : Vec d → Vec d := fun z => (gauge K z)⁻¹ • z
  refine ⟨f '' s, hs.image f (continuousOn_radial K hK h0 hb s hs0), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact radial_mem_frontier K hK h0 hb z (hs0 z hz)
  · exact ⟨x, hxs, radial_fixes_frontier K hK h0 x hx⟩
  · exact ⟨y, hys, radial_fixes_frontier K hK h0 y hy⟩
  · rintro _ ⟨z, hz, rfl⟩ i hzi
    apply havoid z hz i
    have hg : gauge K z ≠ 0 := ((gauge_pos (absorbent_nhds_zero h0)
      (NormedSpace.isVonNBounded_of_isBounded ℝ hb)).mpr (hs0 z hz)).ne'
    exact ((S i).smul_mem_iff (inv_ne_zero hg)).mp hzi

end Hirsch13.Geometry
