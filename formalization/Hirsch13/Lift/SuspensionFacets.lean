import Hirsch13.Lift.SuspensionFacetMap

noncomputable section
namespace Hirsch13.Lift

/-- The actual facet over an old facet and a selected apex. -/
def facetOver {d : ℕ} (P : Polytope d) (hP : P.FullDimensional) (v : P.Vertex)
    (F : P.Facet) (s : ℝ) (hs : s = 1 ∨ s = -1) : (suspension P v).Facet :=
  (exists_suspension_facet P hP v F s hs).choose

theorem facetOver_section {d : ℕ} (P : Polytope d) (hP : P.FullDimensional) (v : P.Vertex)
    (F : P.Facet) (s : ℝ) (hs : s = 1 ∨ s = -1) (x : Vec d) :
    embed x ∈ (facetOver P hP v F s hs).val ↔ x ∈ F.val :=
  (exists_suspension_facet P hP v F s hs).choose_spec.1 x

theorem facetOver_apex {d : ℕ} (P : Polytope d) (hP : P.FullDimensional) (v : P.Vertex)
    (F : P.Facet) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    point v.val s ∈ (facetOver P hP v F s hs).val :=
  (exists_suspension_facet P hP v F s hs).choose_spec.2

theorem facetOver_other_apex_iff {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    point v.val (-s) ∈ (facetOver P hP v F s hs).val ↔ v.val ∈ F.val := by
  let H := facetOver P hP v F s hs
  have hp := facetOver_apex P hP v F s hs
  have hh := exposed_apices_iff P v H.val H.property.2.2.1
  rw [facetOver_section] at hh
  change point v.val s ∈ H.val at hp
  change point v.val (-s) ∈ H.val ↔ v.val ∈ F.val
  rcases hs with hs | hs
  · simp only [hs] at hp ⊢
    exact ⟨fun hl => hh.mpr ⟨hp, hl⟩, fun hv => (hh.mp hv).2⟩
  · simp only [hs, neg_neg] at hp ⊢
    exact ⟨fun hu => hh.mpr ⟨hu, hp⟩, fun hv => (hh.mp hv).1⟩

theorem oldFacet_facetOver {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) (s : ℝ) (hs : s = 1 ∨ s = -1) (hd : 0 < d) :
    oldFacet P hP v hd (facetOver P hP v F s hs) = F := by
  apply Subtype.ext
  ext x
  exact (oldFacet_section P hP v hd _ x).symm.trans (facetOver_section P hP v F s hs x)

theorem facetOver_upper_eq_lower_iff {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) :
    facetOver P hP v F 1 (Or.inl rfl) = facetOver P hP v F (-1) (Or.inr rfl) ↔
      v.val ∈ F.val := by
  constructor
  · intro he
    apply (facetOver_other_apex_iff P hP v F 1 (Or.inl rfl)).mp
    rw [he]
    exact facetOver_apex P hP v F (-1) (Or.inr rfl)
  · intro hv
    apply suspension_facets_eq_of_common_pyramid P v F 1 (by norm_num)
    · rintro _ ⟨x, hx, rfl⟩
      exact (facetOver_section P hP v F 1 _ x).mpr hx
    · rintro _ ⟨x, hx, rfl⟩
      exact (facetOver_section P hP v F (-1) _ x).mpr hx
    · exact facetOver_apex P hP v F 1 _
    · simpa using (facetOver_other_apex_iff P hP v F (-1) (Or.inr rfl)).mpr hv

/-- This is exhaustive over actual new facets, not only over constructed ones. -/
theorem every_facet_eq_facetOver {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (hd : 0 < d) (H : (suspension P v).Facet) :
    H = facetOver P hP v (oldFacet P hP v hd H) 1 (Or.inl rfl) ∨
    H = facetOver P hP v (oldFacet P hP v hd H) (-1) (Or.inr rfl) := by
  have hapex := (suspension_facet_classification P hP v hd H).choose_spec.2
  have heq (s : ℝ) (hs : s = 1 ∨ s = -1) (hp : point v.val s ∈ H.val) :
      H = facetOver P hP v (oldFacet P hP v hd H) s hs := by
    apply suspension_facets_eq_of_common_pyramid P v (oldFacet P hP v hd H) s
      (by rcases hs with rfl | rfl <;> norm_num)
    · rintro _ ⟨x, hx, rfl⟩
      exact (oldFacet_section P hP v hd H x).mpr hx
    · rintro _ ⟨x, hx, rfl⟩
      exact (facetOver_section P hP v _ s hs x).mpr hx
    · exact hp
    · exact facetOver_apex P hP v _ s hs
  exact hapex.elim (fun hp => Or.inl (heq 1 (Or.inl rfl) hp))
    (fun hp => Or.inr (heq (-1) (Or.inr rfl) hp))

/-- When the old facet contains the chosen vertex its lift is its suspension. -/
theorem facetOver_shape_containing {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) (s : ℝ) (hs : s = 1 ∨ s = -1) (hv : v.val ∈ F.val) :
    (facetOver P hP v F s hs).val =
      convexHull ℝ (insert (point v.val 1) (insert (point v.val (-1)) (embed '' F.val))) := by
  let H := facetOver P hP v F s hs
  have hb : embed '' F.val ⊆ H.val := by
    rintro _ ⟨x, hx, rfl⟩
    exact (facetOver_section P hP v F s hs x).mpr hx
  have hap := (exposed_apices_iff P v H.val H.property.2.2.1).mp
    ((facetOver_section P hP v F s hs v.val).mpr hv)
  apply Set.Subset.antisymm
  · rw [Geometry.exposed_eq_convexHull_generators (suspension P v) H.val
      H.property.2.1 H.property.2.2.1]
    apply convexHull_mono
    rintro z ⟨hzgen, hzH⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        ⟨x, (facetOver_section P hP v F s hs x).mp hzH, rfl⟩)
  · exact convexHull_min (Set.insert_subset hap.1 (Set.insert_subset hap.2 hb))
      (H.property.2.2.1.convex (convex_convexHull ℝ _))

/-- When the old facet misses the chosen vertex its two lifts are pyramids. -/
theorem facetOver_shape_missing {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) (s : ℝ) (hs : s = 1 ∨ s = -1) (hv : v.val ∉ F.val) :
    (facetOver P hP v F s hs).val = convexHull ℝ (insert (point v.val s) (embed '' F.val)) := by
  let H := facetOver P hP v F s hs
  have hb : embed '' F.val ⊆ H.val := by
    rintro _ ⟨x, hx, rfl⟩
    exact (facetOver_section P hP v F s hs x).mpr hx
  have hother : point v.val (-s) ∉ H.val := fun hh =>
    hv ((facetOver_other_apex_iff P hP v F s hs).mp hh)
  apply Set.Subset.antisymm
  · rw [Geometry.exposed_eq_convexHull_generators (suspension P v) H.val
      H.property.2.1 H.property.2.2.1]
    apply convexHull_mono
    rintro z ⟨hzgen, hzH⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · rcases hs with hs | hs
      · simp [hs]
      · exact (hother (by simpa [hs] using hzH)).elim
    · rcases hs with hs | hs
      · exact (hother (by simpa [hs] using hzH)).elim
      · simp [hs]
    · exact Set.mem_insert_of_mem _ ⟨x, (facetOver_section P hP v F s hs x).mp hzH, rfl⟩
  · exact convexHull_min (Set.insert_subset (facetOver_apex P hP v F s hs) hb)
      (H.property.2.2.1.convex (convex_convexHull ℝ _))

end Hirsch13.Lift

namespace Hirsch13.Lift

/-- The two pyramids over a missing old facet meet in exactly its embedding. -/
theorem facetOver_inter_eq_embed {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) (hv : v.val ∉ F.val) :
    (facetOver P hP v F 1 (Or.inl rfl)).val ∩
      (facetOver P hP v F (-1) (Or.inr rfl)).val = embed '' F.val := by
  let H := facetOver P hP v F 1 (Or.inl rfl)
  let K := facetOver P hP v F (-1) (Or.inr rfl)
  have hne : (H.val ∩ K.val).Nonempty := by
    obtain ⟨x, hx⟩ := F.property.2.1
    exact ⟨embed x, (facetOver_section P hP v F 1 _ x).mpr hx,
      (facetOver_section P hP v F (-1) _ x).mpr hx⟩
  apply Set.Subset.antisymm
  · rw [Geometry.exposed_eq_convexHull_generators (suspension P v) (H.val ∩ K.val)
      hne (H.property.2.2.1.inter K.property.2.2.1)]
    apply convexHull_min _ ((F.property.2.2.1.convex (convex_convexHull ℝ _)).linear_image embed)
    rintro z ⟨hzgen, hzH, hzK⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · exact (hv ((facetOver_other_apex_iff P hP v F (-1) (Or.inr rfl)).mp
        (by simpa using hzK))).elim
    · exact (hv ((facetOver_other_apex_iff P hP v F 1 (Or.inl rfl)).mp hzH)).elim
    · exact ⟨x, (facetOver_section P hP v F 1 _ x).mp hzH, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(facetOver_section P hP v F 1 _ x).mpr hx,
      (facetOver_section P hP v F (-1) _ x).mpr hx⟩

/-- A missing old facet is a ridge, not a facet, before the final deformation. -/
theorem embedded_facet_isRidge {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) (hv : v.val ∉ F.val) :
    (suspension P v).IsRidge (embed '' F.val) := by
  have hd := F.property.1
  refine ⟨by omega, F.property.2.1.image embed, ?_, ?_⟩
  · rw [← facetOver_inter_eq_embed P hP v F hv]
    exact (facetOver P hP v F 1 (Or.inl rfl)).property.2.2.1.inter
      (facetOver P hP v F (-1) (Or.inr rfl)).property.2.2.1
  · rw [embed_vectorSpan_rank, F.property.2.2.2]
    omega

theorem embedded_facet_not_isFacet {d : ℕ} (P : Polytope d) (v : P.Vertex) (F : P.Facet) :
    ¬(suspension P v).IsFacet (embed '' F.val) := by
  intro hh
  have hd := F.property.1
  have hr := hh.2.2.2
  rw [embed_vectorSpan_rank, F.property.2.2.2] at hr
  omega

/-- This edge is always contracted to the old facet. -/
theorem facetOver_pair_adjacent {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) (hv : v.val ∉ F.val) :
    (suspension P v).facetGraph.Adj (facetOver P hP v F 1 (Or.inl rfl))
      (facetOver P hP v F (-1) (Or.inr rfl)) := by
  refine ⟨fun he => hv ((facetOver_upper_eq_lower_iff P hP v F).mp he), ?_⟩
  rw [facetOver_inter_eq_embed P hP v F hv]
  exact embedded_facet_isRidge P hP v F hv

end Hirsch13.Lift
