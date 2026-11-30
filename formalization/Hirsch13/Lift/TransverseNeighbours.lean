import Hirsch13.Lift.TransverseMap

namespace Hirsch13.Lift

/-- Moving the chosen point within a functional's level preserves that
functional on every mapped old point, even for a displacement outside P. -/
theorem pushMap_preserves_functional {d : ℕ} (v q : Vec d) (t : ℝ)
    (g : Vec d →ₗ[ℝ] ℝ) (hgq : g q = g v) (x : Vec d) :
    g (pushMap v q t x) = g x := by
  by_cases hx : x = v
  · rw [hx, pushMap_chosen]
    simp only [pushPoint, map_add, map_smul, smul_eq_mul, hgq]
    ring
  · rw [pushMap_other _ _ _ _ hx]

/-- The old trace of the new marked level is exactly the old marked vertices. -/
theorem oldTrace_marked_level {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (q : Vec d) (t : ℝ) (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ) (hgq : g q = g v.val) :
    oldTrace P v q t ((push P v q t).carrier ∩ {x | g x = c}) =
      P.carrier.extremePoints ℝ ∩ (P.carrier ∩ {x | g x = c}) := by
  ext x
  constructor
  · rintro ⟨hx, hxR⟩
    refine ⟨hx, hx.1, ?_⟩
    have hh := hxR.2
    change g (pushMap v.val q t x) = c at hh
    rwa [pushMap_preserves_functional _ _ _ g hgq] at hh
  · rintro ⟨hx, hxP, hxc⟩
    refine ⟨hx, ?_, ?_⟩
    · apply subset_convexHull ℝ ((push P v q t).generators : Set (Vec d))
      rw [push_generators_eq_image]
      exact ⟨x, hx, rfl⟩
    · change g (pushMap v.val q t x) = c
      rw [pushMap_preserves_functional _ _ _ g hgq]
      exact hxc

/-- A spanning trace in a marked face forces the entire marked face into
an old facet label. -/
theorem face_subset_label_of_spanning_trace {d k : ℕ} (P : Polytope d)
    (B : Set (Vec d)) (hB : P.IsFaceDim k B) (F : P.Facet)
    (S : Set (Vec d)) (hS : S.Nonempty) (hSB : S ⊆ B) (hSF : S ⊆ F.val)
    (hr : k ≤ Module.finrank ℝ (vectorSpan ℝ S)) : B ⊆ F.val := by
  have hIne : (B ∩ F.val).Nonempty := hS.mono (fun x hx => ⟨hSB hx, hSF hx⟩)
  have hlo := hr.trans (Submodule.finrank_mono (vectorSpan_mono ℝ
    (show S ⊆ B ∩ F.val from fun x hx => ⟨hSB hx, hSF hx⟩)))
  have hhi := Submodule.finrank_mono (vectorSpan_mono ℝ (Set.inter_subset_left : B ∩ F.val ⊆ B))
  rw [hB.2.2] at hhi
  have he := Geometry.face_eq_of_subset_of_same_dim P (B ∩ F.val) B
    ⟨hIne, hB.2.1.inter F.property.2.2.1, le_antisymm hhi hlo⟩ hB Set.inter_subset_left
  intro x hx
  exact ((he.symm ▸ hx) : x ∈ B ∩ F.val).2

/-- Every possible first neighbour of the new base has a label containing
the whole old base ridge. No catalogue of selected neighbours is used. -/
theorem transverse_first_neighbour_label_contains_base {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (B : Set (Vec d)) (hB : P.IsRidge B) (hgen : GenericFaceVertex P v B)
    (q : Vec d) (t : ℝ) (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ)
    (hBeq : B = P.carrier ∩ {x | g x = c}) (hgq : g q = g v.val)
    (newBase : (push P v q t).Facet)
    (hnewBase : newBase.val = (push P v q t).carrier ∩ {x | g x = c})
    (label : (push P v q t).Facet → P.Facet)
    (hlabel : ∀ H, oldTrace P v q t H.val ⊆ (label H).val)
    (H : (push P v q t).Facet) (hAdj : (push P v q t).facetGraph.Adj newBase H) :
    B ⊆ (label H).val := by
  let R := newBase.val ∩ H.val
  let S := oldTrace P v q t R
  have hS := oldTrace_nonempty P v q t R hAdj.2.2.1 hAdj.2.2.2.1
  have hSB : S ⊆ B := by
    rintro x ⟨hx, hxR⟩
    rw [hBeq]
    refine ⟨hx.1, ?_⟩
    have hh := (hnewBase ▸ hxR.1).2
    change g (pushMap v.val q t x) = c at hh
    rwa [pushMap_preserves_functional _ _ _ g hgq] at hh
  have hSF : S ⊆ (label H).val := by
    rintro x ⟨hx, hxR⟩
    exact hlabel H ⟨hx, hxR.2⟩
  apply face_subset_label_of_spanning_trace P B hB.2 (label H) S hS hSB hSF
  have hr := transverse_trace_rank_of_le_marked_rank P v B hgen q t R
    hAdj.2.2.1 hAdj.2.2.2.1 (by rw [hAdj.2.2.2.2, hB.2.2.2])
  rwa [hAdj.2.2.2.2] at hr

/-- The new base itself also has an old label containing the old marked face. -/
theorem transverse_base_label_contains_base {d k : ℕ} (P : Polytope d) (v : P.Vertex)
    (B : Set (Vec d)) (hB : P.IsFaceDim k B)
    (q : Vec d) (t : ℝ) (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ)
    (hBeq : B = P.carrier ∩ {x | g x = c}) (hgq : g q = g v.val)
    (newBase : (push P v q t).Facet)
    (hnewBase : newBase.val = (push P v q t).carrier ∩ {x | g x = c})
    (label : (push P v q t).Facet → P.Facet)
    (hlabel : ∀ H, oldTrace P v q t H.val ⊆ (label H).val) : B ⊆ (label newBase).val := by
  have htrace : oldTrace P v q t newBase.val = P.carrier.extremePoints ℝ ∩ B := by
    rw [hnewBase, oldTrace_marked_level P v q t g c hgq, ← hBeq]
  have hBhull : B = convexHull ℝ (P.carrier.extremePoints ℝ ∩ B) := by
    have he : IsExposed ℝ P.vertexHull.carrier B := by simpa using hB.2.1
    simpa [Polytope.vertexHull] using Geometry.exposed_face_determined_by_generators P.vertexHull B he
  rw [hBhull]
  apply convexHull_min _ ((label newBase).property.2.2.1.convex (convex_convexHull ℝ _))
  rw [← htrace]
  exact hlabel newBase

end Hirsch13.Lift
