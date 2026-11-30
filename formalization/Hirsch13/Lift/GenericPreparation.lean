import Hirsch13.Lift.TransverseRank
import Hirsch13.Lift.GenericPush

namespace Hirsch13.Lift

/-- The actual-vertex map is injective and preserves every vertex for small
parameters, without assuming that the direction point lies inside the hull. -/
theorem push_vertex_map_stable {d : ℕ} (P : Polytope d) (v : P.Vertex) (q : Vec d) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      Set.InjOn (pushMap v.val q t) (P.carrier.extremePoints ℝ) ∧
      ∀ x ∈ P.carrier.extremePoints ℝ,
        pushMap v.val q t x ∈ (push P v q t).carrier.extremePoints ℝ := by
  obtain ⟨εi, hi, hinj⟩ := generators_injective_under_perturbation P.vertexHull
    (pushConfiguration P v q) (fun j => (pushConfiguration_continuous P v q j).continuousAt)
    (pushConfiguration_zero P v q)
  obtain ⟨εv, hv, hverts⟩ := vertices_stable_under_perturbation P.vertexHull
    (pushConfiguration P v q) (fun j => (pushConfiguration_continuous P v q j).continuousAt)
    (pushConfiguration_zero P v q)
  refine ⟨min εi εv, lt_min hi hv, ?_⟩
  intro t ht
  constructor
  · intro x hx y hy he
    let ix : {x : Vec d // x ∈ P.vertexHull.generators} := ⟨x, (P.mem_vertexHull_generators x).mpr hx⟩
    let iy : {x : Vec d // x ∈ P.vertexHull.generators} := ⟨y, (P.mem_vertexHull_generators y).mpr hy⟩
    have hh : pushConfiguration P v q t ix = pushConfiguration P v q t iy := he
    exact congrArg (fun j : {x : Vec d // x ∈ P.vertexHull.generators} => j.val)
      (hinj t (ht.trans_le (min_le_left _ _)) hh)
  · intro x hx
    let w : P.vertexHull.Vertex := ⟨x, by simpa using hx⟩
    exact hverts t (ht.trans_le (min_le_right _ _)) w

/-- Genericity for old finite vertex subsets passes to all subsets of the
actual new vertices other than the moved vertex. -/
theorem genericFaceVertex_after_push {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (F F' : Set (Vec d)) (hF' : affineSpan ℝ F' ≤ affineSpan ℝ F)
    (q : Vec d) (t : ℝ)
    (hw : pushPoint v.val q t ∈ (push P v q t).carrier.extremePoints ℝ)
    (hgeneric : ∀ s : Finset (Vec d), s ⊆ P.vertexHull.generators →
      pushPoint v.val q t ∈ affineSpan ℝ (s : Set (Vec d)) →
      affineSpan ℝ F ≤ affineSpan ℝ (s : Set (Vec d))) :
    GenericFaceVertex (push P v q t) ⟨pushPoint v.val q t, hw⟩ F' := by
  intro S hS hmem
  have hSfin := (push P v q t).finite_extremePoints.subset (fun x hx => (hS hx).1)
  have hSold : S ⊆ P.carrier.extremePoints ℝ := by
    intro x hx
    have hh := (hS hx).1
    rcases (mem_push_generators P v q t x).mp
      ((push P v q t).extremePoints_subset_generators hh) with he | hold
    · exact ((hS hx).2 he).elim
    · exact hold.1
  have hs : hSfin.toFinset ⊆ P.vertexHull.generators := by
    intro x hx
    exact (P.mem_vertexHull_generators x).mpr (hSold (hSfin.mem_toFinset.mp hx))
  have hh := hgeneric hSfin.toFinset hs (by simpa using hmem)
  exact hF'.trans (by simpa using hh)

/-- Removal still spans the marked face after a push, once the unchanged
vertices are protected and the point map is injective. -/
theorem removable_span_after_push {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : Set (Vec d)) (q : Vec d) (t : ℝ)
    (g : Vec d →ₗ[ℝ] ℝ) (c : ℝ) (he : F = P.carrier ∩ {x | g x = c})
    (hspan : affineSpan ℝ ((P.carrier.extremePoints ℝ ∩ F) \ {v.val}) = affineSpan ℝ F)
    (hinj : Set.InjOn (pushMap v.val q t) (P.carrier.extremePoints ℝ))
    (hverts : ∀ x ∈ P.carrier.extremePoints ℝ,
      pushMap v.val q t x ∈ (push P v q t).carrier.extremePoints ℝ)
    (hFsub : (push P v q t).carrier ∩ {x | g x = c} ⊆ F) :
    affineSpan ℝ (((push P v q t).carrier.extremePoints ℝ ∩
      ((push P v q t).carrier ∩ {x | g x = c})) \ {pushPoint v.val q t}) = affineSpan ℝ F := by
  apply le_antisymm
  · apply affineSpan_mono
    intro x hx
    exact hFsub hx.1.2
  · rw [← hspan]
    apply affineSpan_mono
    rintro x ⟨⟨hx, hxF⟩, hxv⟩
    have hmx : pushMap v.val q t x = x := pushMap_other _ _ _ _ hxv
    have hxnew : x ∈ (push P v q t).carrier.extremePoints ℝ := hmx ▸ hverts x hx
    refine ⟨⟨hxnew, hxnew.1, (he ▸ hxF).2⟩, ?_⟩
    intro heq
    have hemap : pushMap v.val q t x = pushMap v.val q t v.val := by
      rw [hmx, pushMap_chosen]
      exact heq
    exact hxv (hinj hx v.property hemap)

end Hirsch13.Lift
