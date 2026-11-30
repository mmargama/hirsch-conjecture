import Hirsch13.Lift.TransverseNeighbours
import Hirsch13.Lift.AffineFlatAvoidance

namespace Hirsch13.Lift

/-- Replacing a removable vertex of a ridge by a point outside its affine
span, within the same supporting hyperplane, creates an actual facet. -/
theorem transverse_marked_level_isFacet {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (B : Set (Vec d)) (hB : P.IsRidge B) (hvB : v.val ∈ B)
    (g : Vec d →ₗ[ℝ] ℝ) (hg : g ≠ 0) (c : ℝ)
    (hb : ∀ x ∈ P.carrier, g x ≤ c) (he : B = P.carrier ∩ {x | g x = c})
    (hrem : affineSpan ℝ ((P.carrier.extremePoints ℝ ∩ B) \ {v.val}) = affineSpan ℝ B)
    (q : Vec d) (hgq : g q = c) (hqspan : q ∉ affineSpan ℝ B)
    (t : ℝ) (ht : t ≠ 0) :
    (push P v q t).IsFacet ((push P v q t).carrier ∩ {x | g x = c}) := by
  let T := (P.carrier.extremePoints ℝ ∩ B) \ {v.val}
  let X := (push P v q t).carrier ∩ {x | g x = c}
  have hgv : g v.val = c := (he ▸ hvB).2
  have hgp : g (pushPoint v.val q t) = c := by
    simp only [pushPoint, map_add, map_smul, smul_eq_mul, hgv, hgq]
    ring
  have hbnew : ∀ x ∈ (push P v q t).generators, g x ≤ c := by
    intro x hx
    rcases (mem_push_generators P v q t x).mp hx with rfl | ⟨hx, hne⟩
    · exact hgp.le
    · exact hb x hx.1
  have hX : IsExposed ℝ (push P v q t).carrier X :=
    Geometry.support_isExposed ((push P v q t).generators : Set (Vec d)) g.toContinuousLinearMap c hbnew
  have hpX : pushPoint v.val q t ∈ X :=
    ⟨subset_convexHull ℝ _ ((mem_push_generators P v q t _).mpr (Or.inl rfl)), hgp⟩
  have hTX : T ⊆ X := by
    rintro x ⟨⟨hx, hxB⟩, hxv⟩
    exact ⟨subset_convexHull ℝ _ ((mem_push_generators P v q t x).mpr (Or.inr ⟨hx, hxv⟩)),
      (he ▸ hxB).2⟩
  have hTne : T.Nonempty := by
    apply (affineSpan_nonempty ℝ).mp
    rw [hrem]
    exact hB.2.1.affineSpan ℝ
  have hpnot : pushPoint v.val q t ∉ affineSpan ℝ T := by
    rw [hrem]
    exact fun hh => hqspan ((pushPoint_mem_flat_iff _ _ _ (mem_affineSpan ℝ hvB) t ht).mp hh)
  have hlo := Submodule.finrank_mono (vectorSpan_mono ℝ
    (Set.insert_subset hpX hTX : insert (pushPoint v.val q t) T ⊆ X))
  rw [insert_vectorSpan_rank T hTne _ hpnot] at hlo
  have hTrank : Module.finrank ℝ (vectorSpan ℝ T) = d - 2 := by
    rw [← direction_affineSpan, hrem, direction_affineSpan, hB.2.2.2]
  rw [hTrank] at hlo
  have hhi := Submodule.finrank_mono
    (Geometry.support_vectorSpan_le_ker X ⟨_, hpX⟩ g c (fun _ hx => hx.2))
  rw [(Geometry.nonzero_functional_kernel_rank g hg).2] at hhi
  refine ⟨by have := hB.1; omega, ⟨_, hpX⟩, hX, ?_⟩
  have hd := hB.1
  change Module.finrank ℝ (vectorSpan ℝ X) = d - 1
  omega

/-- A supporting face away from the moved vertex remains exactly unchanged
when the displacement stays in the same level of its supporting functional. -/
theorem displacement_preserves_disjoint_support_face {d k : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : Set (Vec d)) (hF : P.IsFaceDim k F) (hvF : v.val ∉ F)
    (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ)
    (hb : ∀ x ∈ P.carrier, g x ≤ c) (he : F = P.carrier ∩ {x | g x = c})
    (q : Vec d) (hgq : g q = g v.val) (t : ℝ) :
    (push P v q t).carrier ∩ {x | g x = c} = F ∧ (push P v q t).IsFaceDim k F := by
  let X := (push P v q t).carrier ∩ {x | g x = c}
  have hbnew : ∀ x ∈ (push P v q t).generators, g x ≤ c := by
    intro x hx
    rw [← Finset.mem_coe, push_generators_eq_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [pushMap_preserves_functional _ _ _ g hgq]
    exact hb y hy.1
  have hX : IsExposed ℝ (push P v q t).carrier X :=
    Geometry.support_isExposed ((push P v q t).generators : Set (Vec d)) g.toContinuousLinearMap c hbnew
  have htrace : oldTrace P v q t X = P.carrier.extremePoints ℝ ∩ F := by
    rw [oldTrace_marked_level P v q t g c hgq, ← he]
  have hmap : pushMap v.val q t '' (P.carrier.extremePoints ℝ ∩ F) =
      P.carrier.extremePoints ℝ ∩ F := by
    have hfix : ∀ x ∈ P.carrier.extremePoints ℝ ∩ F, pushMap v.val q t x = x := by
      intro x hx
      exact pushMap_other _ _ _ _ (fun hh => hvF (hh ▸ hx.2))
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      simpa only [hfix y hy] using hy
    · intro x hx
      exact ⟨x, hx, hfix x hx⟩
  have hFhull : F = convexHull ℝ (P.carrier.extremePoints ℝ ∩ F) := by
    have hf' : IsExposed ℝ P.vertexHull.carrier F := by simpa using hF.2.1
    simpa [Polytope.vertexHull] using Geometry.exposed_face_determined_by_generators P.vertexHull F hf'
  have hXF : X = F := by
    rw [Geometry.exposed_face_determined_by_generators (push P v q t) X hX]
    rw [push_generators_eq_image, ← Set.image_inter_preimage]
    change convexHull ℝ (pushMap v.val q t '' oldTrace P v q t X) = F
    rw [htrace, hmap, ← hFhull]
  exact ⟨hXF, hF.1, hXF ▸ hX, hF.2.2⟩

end Hirsch13.Lift
