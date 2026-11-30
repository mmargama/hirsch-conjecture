import Hirsch13.Lift.SuspensionFacetCandidates

namespace Hirsch13.Lift

@[simp] theorem point_project {d : ℕ} (y : Vec (d + 1)) :
    point (project y) (y 0) = y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [point, project]

theorem linear_map_point {d : ℕ} (g : Vec (d + 1) →ₗ[ℝ] ℝ) (x : Vec d) (h : ℝ) :
    g (point x h) = g (embed x) + h * g (point 0 1) := by
  have he : point x h = embed x + h • point 0 1 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [point, embed, Matrix.vecHead, Matrix.vecTail]
  rw [he, map_add, map_smul, smul_eq_mul]

theorem vectorSpan_convexHull_eq {d : ℕ} (s : Set (Vec d)) :
    vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

/-- A new facet has positive affine dimension when the old ambient dimension
is positive, and therefore cannot be supported on just one generator. -/
theorem suspension_facet_not_subset_singleton {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (hd : 0 < d) (H : (suspension P v).Facet) (p : Vec (d + 1)) :
    ¬H.val ⊆ {p} := by
  intro hsub
  have hh := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  rw [H.property.2.2.2, vectorSpan_singleton, finrank_bot] at hh
  omega

/-- Both apices in a face force the embedded original vertex into that face. -/
theorem embedded_chosen_mem_of_both_apices {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (H : (suspension P v).Facet) (hu : point v.val 1 ∈ H.val)
    (hl : point v.val (-1) ∈ H.val) : embed v.val ∈ H.val := by
  have hc := H.property.2.2.1.convex (convex_convexHull ℝ _)
  have hm := hc hu hl (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  convert hm using 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num [embed, point, Matrix.vecHead, Matrix.vecTail]
  · simp [embed, point, Matrix.vecHead, Matrix.vecTail]
    ring

/-- Every new facet contains a zero-height old generator. -/
theorem suspension_facet_has_old_generator {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (hd : 0 < d) (H : (suspension P v).Facet) :
    ∃ x ∈ P.generators, embed x ∈ H.val := by
  by_contra hn
  push_neg at hn
  have hHull := Geometry.exposed_eq_convexHull_generators (suspension P v) H.val
    H.property.2.1 H.property.2.2.1
  by_cases hu : point v.val 1 ∈ H.val
  · have hl : point v.val (-1) ∉ H.val := by
      intro hl
      exact hn v.val (P.extremePoints_subset_generators v.property)
        (embedded_chosen_mem_of_both_apices P v H hu hl)
    apply suspension_facet_not_subset_singleton P v hd H (point v.val 1)
    rw [hHull]
    apply convexHull_min _ (convex_singleton _)
    rintro z ⟨hzgen, hzH⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Set.mem_singleton _
    · exact (hl hzH).elim
    · exact (hn x hx hzH).elim
  · apply suspension_facet_not_subset_singleton P v hd H (point v.val (-1))
    rw [hHull]
    apply convexHull_min _ (convex_singleton _)
    rintro z ⟨hzgen, hzH⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · exact (hu hzH).elim
    · exact Set.mem_singleton _
    · exact (hn x hx hzH).elim

theorem restricted_facet_normal_ne_zero {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (hd : 0 < d) (H : (suspension P v).Facet)
    (g : Vec (d + 1) →ₗ[ℝ] ℝ) (hg : g ≠ 0) (c : ℝ)
    (hbound : ∀ y ∈ (suspension P v).carrier, g y ≤ c)
    (heq : H.val = (suspension P v).carrier ∩ {y | g y = c}) :
    g.comp embed ≠ 0 := by
  intro hz
  have hfzero : ∀ x : Vec d, g (embed x) = 0 := by
    intro x
    exact congrArg (fun f : Vec d →ₗ[ℝ] ℝ => f x) hz
  obtain ⟨x, hx, hxH⟩ := suspension_facet_has_old_generator P v hd H
  have hxc : g (embed x) = c := (heq ▸ hxH).2
  have hc : c = 0 := by rw [hfzero x] at hxc; exact hxc.symm
  have hu := hbound _ (upper_mem_suspension P v)
  have hl := hbound _ (lower_mem_suspension P v)
  rw [linear_map_point, hfzero, hc] at hu hl
  have ha : g (point 0 1) = 0 := by linarith
  apply hg
  apply LinearMap.ext
  intro y
  change g y = 0
  rw [← point_project y, linear_map_point, hfzero, ha, mul_zero, add_zero]

theorem opposite_apex_mem_span {d : ℕ} (F : Set (Vec d)) (v : Vec d)
    (hv : v ∈ F) (s : ℝ) :
    point v (-s) ∈ affineSpan ℝ (insert (point v s) (embed '' F)) := by
  let A := affineSpan ℝ (insert (point v s) (embed '' F))
  have hp : point v s ∈ A := mem_affineSpan ℝ (Set.mem_insert _ _)
  have hb : embed v ∈ A :=
    mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem embed hv))
  have hh := A.smul_vsub_vadd_mem (-1) hp hb hb
  convert hh using 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [point, embed, Matrix.vecHead, Matrix.vecTail]

/-- Every actual new facet has an actual old facet as its height-zero section
and contains at least one apex. Combined with the common-pyramid uniqueness
lemma this is a complete facet classification. -/
theorem suspension_facet_classification {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (hd : 0 < d) (H : (suspension P v).Facet) :
    ∃ F : P.Facet, (∀ x : Vec d, embed x ∈ H.val ↔ x ∈ F.val) ∧
      (point v.val 1 ∈ H.val ∨ point v.val (-1) ∈ H.val) := by
  obtain ⟨g, hg, c, hbound, heq⟩ := Geometry.facet_support_nonzero
    (suspension P v) (suspension_fullDimensional P v hP) H
  let f := g.comp embed
  let F : Set (Vec d) := P.carrier ∩ {x | f x = c}
  have hf : f ≠ 0 := restricted_facet_normal_ne_zero P v hd H g hg c hbound heq
  have hfbound : ∀ x ∈ P.carrier, f x ≤ c :=
    fun x hx => hbound _ (embed_mem_suspension P v hx)
  have hsection : ∀ x : Vec d, embed x ∈ H.val ↔ x ∈ F := by
    intro x
    constructor
    · intro hx
      exact ⟨by simpa using project_mem_original P v (H.property.2.2.1.subset hx),
        (heq ▸ hx).2⟩
    · intro hx
      rw [heq]
      exact ⟨embed_mem_suspension P v hx.1, hx.2⟩
  obtain ⟨x, hx, hxH⟩ := suspension_facet_has_old_generator P v hd H
  have hFne : F.Nonempty := ⟨x, (hsection x).mp hxH⟩
  have hFex : IsExposed ℝ P.carrier F :=
    Geometry.support_isExposed (P.generators : Set (Vec d)) f.toContinuousLinearMap c
      (fun x hx => hfbound x (subset_convexHull ℝ _ hx))
  have hFker := Geometry.support_vectorSpan_le_ker F hFne f c (fun _ hy => hy.2)
  have hFupper := Submodule.finrank_mono hFker
  rw [(Geometry.nonzero_functional_kernel_rank f hf).2] at hFupper
  have hHull := Geometry.exposed_eq_convexHull_generators (suspension P v) H.val
    H.property.2.1 H.property.2.2.1
  have hapices : point v.val 1 ∈ H.val ∨ point v.val (-1) ∈ H.val := by
    by_contra hn
    push_neg at hn
    have hsub : H.val ⊆ convexHull ℝ (embed '' F) := by
      rw [hHull]
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro z ⟨hzgen, hzH⟩
      rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
      · exact (hn.1 hzH).elim
      · exact (hn.2 hzH).elim
      · exact subset_convexHull ℝ _ ⟨x, (hsection x).mp hzH, rfl⟩
    have hr := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
    rw [H.property.2.2.2, vectorSpan_convexHull_eq, embed_vectorSpan_rank] at hr
    omega
  obtain ⟨s, hs, hapex⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ point v.val s ∈ H.val := by
    rcases hapices with hu | hl
    · exact ⟨1, Or.inl rfl, hu⟩
    · exact ⟨-1, Or.inr rfl, hl⟩
  let A := affineSpan ℝ (insert (point v.val s) (embed '' F))
  have hpA : point v.val s ∈ A := mem_affineSpan ℝ (Set.mem_insert _ _)
  have hsubA : H.val ⊆ (A : Set (Vec (d + 1))) := by
    rw [hHull]
    apply convexHull_min _ A.convex
    rintro z ⟨hzgen, hzH⟩
    rcases (mem_suspension_generators P v z).mp hzgen with rfl | rfl | ⟨x, hx, rfl⟩
    · rcases hs with hs | hs
      · simpa [hs] using hpA
      · have hvF := (hsection v.val).mp (embedded_chosen_mem_of_both_apices P v H hzH
          (by simpa [hs] using hapex))
        simpa [A, hs] using opposite_apex_mem_span F v.val hvF s
    · rcases hs with hs | hs
      · have hvF := (hsection v.val).mp (embedded_chosen_mem_of_both_apices P v H
          (by simpa [hs] using hapex) hzH)
        simpa [A, hs] using opposite_apex_mem_span F v.val hvF s
      · simpa [hs] using hpA
    · exact mem_affineSpan ℝ (Set.mem_insert_of_mem _ ⟨x, (hsection x).mp hzH, rfl⟩)
  have hAdim : Module.finrank ℝ (vectorSpan ℝ (A : Set (Vec (d + 1)))) =
      Module.finrank ℝ (vectorSpan ℝ F) + 1 := by
    rw [← AffineSubspace.direction_eq_vectorSpan]
    dsimp only [A]
    rw [direction_affineSpan]
    exact pyramid_vectorSpan_rank F hFne _ (by rcases hs with rfl | rfl <;> norm_num)
  have hFlo := Submodule.finrank_mono (vectorSpan_mono ℝ hsubA)
  rw [H.property.2.2.2, hAdim] at hFlo
  have hFdim : Module.finrank ℝ (vectorSpan ℝ F) = d - 1 := by omega
  exact ⟨⟨F, hd, hFne, hFex, hFdim⟩, hsection, hapices⟩

end Hirsch13.Lift
