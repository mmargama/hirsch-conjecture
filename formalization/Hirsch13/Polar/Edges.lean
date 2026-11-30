import Hirsch13.Polar.MinimalFace
noncomputable section

namespace Hirsch13.Polar

def polarMidpoint {d : ℕ} (u v : Vec d) : Vec d := (1/2 : ℝ) • u + (1/2 : ℝ) • v

theorem polarMidpoint_mem {d : ℕ} (P : Polytope d) (u v : Vec d)
    (hu : u ∈ ordinaryPolar P.carrier) (hv : v ∈ ordinaryPolar P.carrier) :
    polarMidpoint u v ∈ ordinaryPolar P.carrier :=
  ordinaryPolar_convex _ hu hv (by norm_num) (by norm_num) (by norm_num)

theorem active_at_midpoint {d : ℕ} (P : Polytope d) (u v : Vec d)
    (hu : u ∈ ordinaryPolar P.carrier) (hv : v ∈ ordinaryPolar P.carrier)
    (x : Vec d) (hx : x ∈ P.carrier) :
    dot x (polarMidpoint u v) = 1 ↔ dot x u = 1 ∧ dot x v = 1 := by
  have h1 := hu x hx
  have h2 := hv x hx
  have he : dot x (polarMidpoint u v) = (1/2 : ℝ) * dot x u + (1/2 : ℝ) * dot x v := by
    change (Geometry.dotLinear x) ((1/2 : ℝ) • u + (1/2 : ℝ) • v) = _
    rw [map_add, map_smul, map_smul]
    rfl
  rw [he]
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h,h'⟩; rw [h,h']; norm_num

theorem midpoint_minimal_contains_endpoints {d : ℕ} (P : Polytope d) (u v : Vec d)
    (hu : u ∈ ordinaryPolar P.carrier) (hv : v ∈ ordinaryPolar P.carrier) :
    u ∈ minimalPolarFace P (polarMidpoint u v) ∧ v ∈ minimalPolarFace P (polarMidpoint u v) := by
  have hh : ∀ x ∈ activeNormals P (polarMidpoint u v), dot x u = 1 ∧ dot x v = 1 := by
    intro x hx
    exact (active_at_midpoint P u v hu hv x
      (subset_convexHull ℝ _ (Finset.mem_filter.mp hx).1)).mp (Finset.mem_filter.mp hx).2
  exact ⟨⟨hu, fun x hx => (hh x hx).1⟩, ⟨hv, fun x hx => (hh x hx).2⟩⟩

theorem vectorSpan_rank_pos_of_distinct {d : ℕ} (S : Set (Vec d)) (u v : Vec d)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    1 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
  have hsub : ({u,v} : Set (Vec d)) ⊆ S := by
    intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hu
    · exact Set.mem_singleton_iff.mp hx ▸ hv
  have hh := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  have hr : Module.finrank ℝ (vectorSpan ℝ ({u,v} : Set (Vec d))) = 1 := by
    rw [vectorSpan_pair]
    apply finrank_span_singleton
    exact sub_ne_zero.mpr hne
  rwa [hr] at hh

/-- Polar edges are recognised by the rank of the primal constraints active
at the midpoint of their two distinct endpoints. -/
theorem polar_edge_iff_active_rank {d : ℕ} (P : Polytope d) (hd : 2 ≤ d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) (u v : Vec d)
    (hu : u ∈ ordinaryPolar P.carrier) (hv : v ∈ ordinaryPolar P.carrier) (hne : u ≠ v) :
    (∃ E, (ordinaryPolarPolytope P h0).IsFaceDim 1 E ∧ u ∈ E ∧ v ∈ E) ↔
      Module.finrank ℝ (Submodule.span ℝ (activeNormals P (polarMidpoint u v) : Set (Vec d))) = d-1 := by
  let m := polarMidpoint u v
  have hm := polarMidpoint_mem P u v hu hv
  have hend := midpoint_minimal_contains_endpoints P u v hu hv
  have hpos := vectorSpan_rank_pos_of_distinct _ u v hend.1 hend.2 hne
  have hdim := active_rank_add_kernel_rank P m
  rw [← minimalPolarFace_vectorSpan P m hm] at hdim
  constructor
  · rintro ⟨E,hE,huE,hvE⟩
    have hmE : m ∈ E := hE.2.1.convex (convex_convexHull ℝ _) huE hvE
      (by norm_num) (by norm_num) (by norm_num)
    have hEx : IsExposed ℝ (ordinaryPolar P.carrier) E := by
      simpa only [ordinaryPolarPolytope_carrier] using hE.2.1
    have hsub := minimalPolarFace_subset_exposed P m hm E hEx hmE
    have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
    rw [hE.2.2] at hle
    change 1 ≤ Module.finrank ℝ (vectorSpan ℝ (minimalPolarFace P m)) at hpos
    dsimp only [m] at hdim hle hpos ⊢
    have hrk := le_antisymm hle hpos
    rw [hrk] at hdim
    exact Nat.eq_sub_of_add_eq hdim
  · intro hr
    have hdim' : Module.finrank ℝ (vectorSpan ℝ (minimalPolarFace P m)) = 1 := by
      change Module.finrank ℝ (Submodule.span ℝ (activeNormals P m : Set (Vec d))) = d-1 at hr
      dsimp only [m] at hdim hr ⊢
      rw [hr] at hdim
      exact Nat.add_left_cancel (hdim.trans (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm)
    exact ⟨minimalPolarFace P m,
      ⟨⟨m,self_mem_minimalPolarFace P m hm⟩,minimalPolarFace_isExposed P h0 m,hdim'⟩,hend⟩

end Hirsch13.Polar
