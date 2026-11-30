import Hirsch13.Lift.Suspension
import Hirsch13.Geometry.Faces

namespace Hirsch13.Lift

theorem project_comp_embed {d : ℕ} :
    (project : Vec (d + 1) →ₗ[ℝ] Vec d).comp embed = LinearMap.id := by
  ext x i
  simp

theorem embed_vectorSpan_rank {d : ℕ} (F : Set (Vec d)) :
    Module.finrank ℝ (vectorSpan ℝ (embed '' F)) = Module.finrank ℝ (vectorSpan ℝ F) := by
  have heq : vectorSpan ℝ (embed '' F) = (vectorSpan ℝ F).map embed :=
    (embed.toAffineMap.vectorSpan_image_eq_submodule_map (s := F)).symm
  rw [heq]
  have hback : ((vectorSpan ℝ F).map embed).map project = vectorSpan ℝ F := by
    rw [← Submodule.map_comp, project_comp_embed, Submodule.map_id]
  have hle := Submodule.finrank_map_le project ((vectorSpan ℝ F).map embed)
  rw [hback] at hle
  exact le_antisymm (Submodule.finrank_map_le embed (vectorSpan ℝ F)) hle

/-- A point at nonzero new height increases the affine dimension of any
nonempty embedded set by exactly one. -/
theorem pyramid_vectorSpan_rank {d : ℕ} (F : Set (Vec d)) (hne : F.Nonempty)
    (p : Vec (d + 1)) (hp : p 0 ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ (insert p (embed '' F))) =
      Module.finrank ℝ (vectorSpan ℝ F) + 1 := by
  let S := vectorSpan ℝ (embed '' F)
  let T := vectorSpan ℝ (insert p (embed '' F))
  let height : Vec (d + 1) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hS : S ≤ LinearMap.ker height := by
    apply Geometry.support_vectorSpan_le_ker (embed '' F) (hne.image embed) height 0
    rintro y ⟨x, hx, rfl⟩
    simp [height]
  have hST : S ≤ T := vectorSpan_mono ℝ (Set.subset_insert _ _)
  have hneST : S ≠ T := by
    intro he
    obtain ⟨q, hq⟩ := hne
    have hh : p - embed q ∈ T :=
      vsub_mem_vectorSpan ℝ (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_image_of_mem embed hq))
    have hhh := hS (he.symm ▸ hh)
    apply hp
    change height (p - embed q) = 0 at hhh
    simpa [height] using hhh
  have hlow := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hST hneST)
  have hu := finrank_vectorSpan_insert_le_set ℝ (embed '' F) p
  have he := embed_vectorSpan_rank F
  change Module.finrank ℝ S < Module.finrank ℝ T at hlow
  change Module.finrank ℝ T ≤ Module.finrank ℝ S + 1 at hu
  change Module.finrank ℝ S = Module.finrank ℝ (vectorSpan ℝ F) at he
  change Module.finrank ℝ T = _
  omega

end Hirsch13.Lift
