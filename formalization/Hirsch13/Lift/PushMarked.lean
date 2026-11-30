import Hirsch13.Lift.PushRefinement

namespace Hirsch13.Lift

/-- A face disjoint from the pushed vertex is exactly unchanged by a push
of parameter less than one towards a point in the old polytope. -/
theorem push_preserves_disjoint_face {d k : ℕ} (P : Polytope d) (v : P.Vertex)
    (q : Vec d) (hq : q ∈ P.carrier) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (F : Set (Vec d)) (hF : P.IsFaceDim k F) (hv : v.val ∉ F) :
    (push P v q t).IsFaceDim k F := by
  obtain ⟨g, c, hb, he⟩ := Geometry.nonempty_exposed_support P F hF.1 hF.2.1
  have hgv : g v.val < c := by
    have hle := hb _ v.property.1
    by_contra hn
    have heq : g v.val = c := le_antisymm hle (le_of_not_gt hn)
    exact hv (he.symm ▸ (show v.val ∈ P.carrier ∩ {x | g x = c} from ⟨v.property.1, heq⟩))
  have hgp : g (pushPoint v.val q t) < c := by
    have hgq := hb q hq
    simp only [Set.mem_setOf_eq, pushPoint, map_add, map_smul, smul_eq_mul]
    nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hgv),
      mul_nonneg ht0 (sub_nonneg.mpr hgq)]
  let X := (push P v q t).carrier ∩ {x | g x = c}
  have hX : IsExposed ℝ (push P v q t).carrier X :=
    Geometry.support_isExposed ((push P v q t).generators : Set (Vec d)) g.toContinuousLinearMap c
      (fun x hx => hb x (push_carrier_subset P v q hq t ht0 ht1.le (subset_convexHull ℝ _ hx)))
  have hactive : ((push P v q t).generators : Set (Vec d)) ∩ X =
      P.carrier.extremePoints ℝ ∩ F := by
    ext x
    constructor
    · rintro ⟨hxgen, hxX⟩
      rcases (mem_push_generators P v q t x).mp hxgen with rfl | ⟨hx, hxv⟩
      · exact (hgp.ne hxX.2).elim
      · exact ⟨hx, he.symm ▸ (show x ∈ P.carrier ∩ {x | g x = c} from ⟨hx.1, hxX.2⟩)⟩
    · rintro ⟨hx, hxF⟩
      have hxv : x ≠ v.val := fun heq => hv (heq ▸ hxF)
      have hxgen := (mem_push_generators P v q t x).mpr (Or.inr ⟨hx, hxv⟩)
      exact ⟨hxgen, subset_convexHull ℝ _ hxgen, (he ▸ hxF).2⟩
  have hFhull : F = convexHull ℝ (P.carrier.extremePoints ℝ ∩ F) := by
    have hf' : IsExposed ℝ P.vertexHull.carrier F := by simpa using hF.2.1
    simpa [Polytope.vertexHull] using Geometry.exposed_face_determined_by_generators P.vertexHull F hf'
  have hXF : X = F := by
    rw [Geometry.exposed_face_determined_by_generators (push P v q t) X hX, hactive, ← hFhull]
  exact ⟨hF.1, hXF ▸ hX, hF.2.2⟩

/-- A marked supporting face keeps its dimension if the unchanged old
vertices already span it. This explicit condition is the removability
obligation discharged when choosing the vertex in Task 10D. -/
theorem push_preserves_marked_face_dimension {d k : ℕ} (P : Polytope d) (v : P.Vertex)
    (q : Vec d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (F : Set (Vec d)) (hF : P.IsFaceDim k F) (hv : v.val ∈ F) (hq : q ∈ F)
    (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ) (hb : ∀ x ∈ P.carrier, g x ≤ c)
    (he : F = P.carrier ∩ {x | g x = c})
    (hspan : affineSpan ℝ ((P.carrier.extremePoints ℝ ∩ F) \ {v.val}) = affineSpan ℝ F) :
    (push P v q t).IsFaceDim k ((push P v q t).carrier ∩ {x | g x = c}) := by
  let A := (P.carrier.extremePoints ℝ ∩ F) \ {v.val}
  let X := (push P v q t).carrier ∩ {x | g x = c}
  have hsub : X ⊆ F := by
    intro x hx
    rw [he]
    exact ⟨push_carrier_subset P v q (hF.2.1.subset hq) t ht0 ht1 hx.1, hx.2⟩
  have hpX : pushPoint v.val q t ∈ X := by
    constructor
    · exact subset_convexHull ℝ _ ((mem_push_generators P v q t _).mpr (Or.inl rfl))
    · have hgv : g v.val = c := (he ▸ hv).2
      have hgq : g q = c := (he ▸ hq).2
      simp only [Set.mem_setOf_eq, pushPoint, map_add, map_smul, smul_eq_mul, hgv, hgq]
      ring
  have hX : IsExposed ℝ (push P v q t).carrier X :=
    Geometry.support_isExposed ((push P v q t).generators : Set (Vec d)) g.toContinuousLinearMap c
      (fun x hx => hb x (push_carrier_subset P v q (hF.2.1.subset hq) t ht0 ht1
        (subset_convexHull ℝ _ hx)))
  have hAX : A ⊆ X := by
    rintro x ⟨⟨hx, hxF⟩, hxv⟩
    exact ⟨subset_convexHull ℝ _ ((mem_push_generators P v q t x).mpr (Or.inr ⟨hx, hxv⟩)),
      (he ▸ hxF).2⟩
  have hArank : Module.finrank ℝ (vectorSpan ℝ A) = k := by
    rw [← direction_affineSpan, hspan, direction_affineSpan, hF.2.2]
  have hlo := Submodule.finrank_mono (vectorSpan_mono ℝ hAX)
  rw [hArank] at hlo
  have hhi := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  rw [hF.2.2] at hhi
  exact ⟨⟨_, hpX⟩, hX, le_antisymm hhi hlo⟩

/-- Coverage by a marked supporting face and a disjoint face survives the
push: the first may change its shape; every vertex of the second stays put. -/
theorem push_marked_cover {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d)
    (t : ℝ) (F G : Set (Vec d)) (hv : v.val ∈ F) (hq : q ∈ F)
    (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ) (he : F = P.carrier ∩ {x | g x = c})
    (hcover : ∀ w : P.Vertex, w.val ∈ F ∪ G) :
    ∀ w : (push P v q t).Vertex,
      w.val ∈ ((push P v q t).carrier ∩ {x | g x = c}) ∪ G := by
  intro w
  rcases (mem_push_generators P v q t w.val).mp
    ((push P v q t).extremePoints_subset_generators w.property) with hw | ⟨hw, hwv⟩
  · left
    refine ⟨w.property.1, ?_⟩
    rw [hw]
    have hgv : g v.val = c := (he ▸ hv).2
    have hgq : g q = c := (he ▸ hq).2
    simp only [Set.mem_setOf_eq, pushPoint, map_add, map_smul, smul_eq_mul, hgv, hgq]
    ring
  · rcases hcover ⟨w.val, hw⟩ with hF | hG
    · exact Or.inl ⟨w.property.1, (he ▸ hF).2⟩
    · exact Or.inr hG

end Hirsch13.Lift

namespace Hirsch13.Lift

theorem push_preserves_disjoint_level {d k : ℕ} (P : Polytope d) (v : P.Vertex)
    (q : Vec d) (hq : q ∈ P.carrier) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (F : Set (Vec d)) (hF : P.IsFaceDim k F) (hv : v.val ∉ F)
    (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ) (he : F = P.carrier ∩ {x | g x = c}) :
    (push P v q t).carrier ∩ {x | g x = c} = F := by
  have hf := push_preserves_disjoint_face P v q hq t ht0 ht1 F hF hv
  ext x
  constructor
  · intro hx
    rw [he]
    exact ⟨push_carrier_subset P v q hq t ht0 ht1.le hx.1, hx.2⟩
  · intro hx
    exact ⟨hf.2.1.subset hx, (he ▸ hx).2⟩

/-- Every new facet containing the moved marked face receives an old label
containing the entire original marked face. This will identify every possible
first neighbour after the later transverse deformation. -/
theorem push_labels_respect_marked_face {d k : ℕ} (P : Polytope d) (v : P.Vertex)
    (q : Vec d) (t : ℝ) (F : Set (Vec d)) (hF : P.IsFaceDim k F)
    (hv : v.val ∈ F) (hq : q ∈ F) (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ)
    (he : F = P.carrier ∩ {x | g x = c})
    (label : (push P v q t).Facet → P.Facet)
    (hlabel : ∀ H, oldTrace P v q t H.val ⊆ (label H).val)
    (H : (push P v q t).Facet)
    (hFH : (push P v q t).carrier ∩ {x | g x = c} ⊆ H.val) : F ⊆ (label H).val := by
  have hFhull : F = convexHull ℝ (P.carrier.extremePoints ℝ ∩ F) := by
    have hf' : IsExposed ℝ P.vertexHull.carrier F := by simpa using hF.2.1
    simpa [Polytope.vertexHull] using Geometry.exposed_face_determined_by_generators P.vertexHull F hf'
  rw [hFhull]
  apply convexHull_min _ ((label H).property.2.2.1.convex (convex_convexHull ℝ _))
  rintro x ⟨hx, hxF⟩
  apply hlabel H
  refine ⟨hx, hFH ⟨?_, ?_⟩⟩
  · apply subset_convexHull ℝ ((push P v q t).generators : Set (Vec d))
    rw [push_generators_eq_image]
    exact ⟨x, hx, rfl⟩
  · by_cases hxv : x = v.val
    · rw [hxv, pushMap_chosen]
      have hgv : g v.val = c := (he ▸ hv).2
      have hgq : g q = c := (he ▸ hq).2
      simp only [Set.mem_setOf_eq, pushPoint, map_add, map_smul, smul_eq_mul, hgv, hgq]
      ring
    · rw [pushMap_other _ _ _ _ hxv]
      exact (he ▸ hxF).2

end Hirsch13.Lift
