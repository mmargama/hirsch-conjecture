import Hirsch13.SeedVertices
import Hirsch13.ListedFacets
import Hirsch13.Data.BaseChecks

noncomputable section
namespace Hirsch13
open Geometry Certificates
set_option maxRecDepth 8192

def heightNormal : Vec 5 := Pi.single 4 1

theorem dot_heightNormal (x : Vec 5) : dot heightNormal x = x 4 := by
  simp [heightNormal, dot, Pi.single_apply]

theorem dot_neg_heightNormal (x : Vec 5) : dot (-heightNormal) x = -x 4 := by
  calc
    dot (-heightNormal) x = -(dot heightNormal x) := by
      simp [dot, Finset.sum_neg_distrib]
    _ = -x 4 := by rw [dot_heightNormal]

theorem heightNormal_ne_zero : heightNormal ≠ 0 := by
  intro h
  have h4 := congrFun h 4
  norm_num [heightNormal, Pi.single_apply] at h4

theorem negative_base_normal_cast :
    castPoint (Data.facets Data.negativeBase).normal = -heightNormal := by
  rw [Data.negativeBase_normal]
  ext j
  fin_cases j <;> norm_num [castPoint, heightNormal, Pi.single_apply] <;> decide

theorem positive_base_normal_cast :
    castPoint (Data.facets Data.positiveBase).normal = heightNormal := by
  rw [Data.positiveBase_normal]
  ext j
  fin_cases j <;> norm_num [castPoint, heightNormal, Pi.single_apply] <;> decide

def seedLowerBase : seed.Facet := listedFacet Data.negativeBase
def seedUpperBase : seed.Facet := listedFacet Data.positiveBase

theorem seedLowerBase_eq : seedLowerBase.val = seed.carrier ∩ {x | x 4 = -1} := by
  change seed.carrier ∩ {x | dot (castPoint (Data.facets Data.negativeBase).normal) x =
    ((Data.facets Data.negativeBase).offset : ℝ)} = _
  rw [negative_base_normal_cast, Data.negativeBase_offset]
  ext x
  simp [dot_neg_heightNormal, neg_eq_iff_eq_neg]

theorem seedUpperBase_eq : seedUpperBase.val = seed.carrier ∩ {x | x 4 = 1} := by
  change seed.carrier ∩ {x | dot (castPoint (Data.facets Data.positiveBase).normal) x =
    ((Data.facets Data.positiveBase).offset : ℝ)} = _
  rw [positive_base_normal_cast, Data.positiveBase_offset]
  ext x
  simp [dot_heightNormal]

theorem seed_support_bound (i : Fin 164) : ∀ x ∈ seed.carrier,
    dot (castPoint (Data.facets i).normal) x ≤ ((Data.facets i).offset : ℝ) := by
  apply dot_le_on_convexHull (seed.generators : Set (Vec 5))
  intro x hx
  classical
  rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  change dot (castPoint (Data.facets i).normal) (castPoint (Data.vertices j)) ≤ _
  rw [cast_intDot]
  exact_mod_cast (Data.all_facets_valid i).2.1 j |>.1

theorem seed_slab : ∀ x ∈ seed.carrier, (-1 : ℝ) ≤ x 4 ∧ x 4 ≤ 1 := by
  intro x hx
  have hl := seed_support_bound Data.negativeBase x hx
  have hu := seed_support_bound Data.positiveBase x hx
  rw [negative_base_normal_cast, dot_neg_heightNormal, Data.negativeBase_offset] at hl
  rw [positive_base_normal_cast, dot_heightNormal, Data.positiveBase_offset] at hu
  norm_num at hl hu
  exact ⟨by linarith, hu⟩

theorem seed_bases_disjoint : Disjoint seedLowerBase.val seedUpperBase.val := by
  apply Set.disjoint_left.mpr
  intro x hl hu
  rw [seedLowerBase_eq] at hl
  rw [seedUpperBase_eq] at hu
  have he := hl.2.symm.trans hu.2
  norm_num at he

theorem seed_bases_distinct : seedLowerBase ≠ seedUpperBase := by
  intro h
  have hi := listedFacet_injective h
  exact (by decide : Data.negativeBase ≠ Data.positiveBase) hi

theorem seed_bases_cover (v : seed.Vertex) : v.val ∈ seedLowerBase.val ∪ seedUpperBase.val := by
  obtain ⟨i, rfl⟩ := seedVertexEquiv.surjective v
  rw [seedLowerBase_eq, seedUpperBase_eq]
  have hm : castPoint (Data.vertices i) ∈ seed.carrier := generator_mem_hull Data.vertices i
  rcases Data.input_heights i with hi | hi
  · left
    refine ⟨hm, ?_⟩
    change (Data.vertices i 4 : ℝ) = -1
    exact_mod_cast hi
  · right
    refine ⟨hm, ?_⟩
    change (Data.vertices i 4 : ℝ) = 1
    exact_mod_cast hi

theorem seed_bases_partition (v : seed.Vertex) :
    v.val ∈ seedLowerBase.val ↔ v.val ∉ seedUpperBase.val := by
  constructor
  · intro hl hu
    exact Set.disjoint_left.mp seed_bases_disjoint hl hu
  · intro hn
    rcases seed_bases_cover v with hl | hu
    · exact hl
    · exact (hn hu).elim

def seedFacetVertexEquiv (i : Fin 164) :
    {j : Fin 18 // j ∈ (Data.facets i).members} ≃
      {v : seed.Vertex // v.val ∈ (listedFacet i).val} :=
  seedVertexEquiv.subtypeEquiv (fun j =>
    (generator_mem_face_iff Data.vertices (Data.facets i) (Data.all_facets_valid i) j).symm)

theorem seed_facet_vertex_count (i : Fin 164) :
    Nat.card {v : seed.Vertex // v.val ∈ (listedFacet i).val} = (Data.facets i).members.card := by
  rw [← Nat.card_congr (seedFacetVertexEquiv i)]
  simp

theorem seed_lower_vertex_count :
    Nat.card {v : seed.Vertex // v.val ∈ seedLowerBase.val} = 9 := by
  change Nat.card {v : seed.Vertex // v.val ∈ (listedFacet Data.negativeBase).val} = 9
  rw [seed_facet_vertex_count, Data.facet_sizes]
  simp

theorem seed_upper_vertex_count :
    Nat.card {v : seed.Vertex // v.val ∈ seedUpperBase.val} = 9 := by
  change Nat.card {v : seed.Vertex // v.val ∈ (listedFacet Data.positiveBase).val} = 9
  rw [seed_facet_vertex_count, Data.facet_sizes]
  simp

/-- The actual seed hull with both geometric bases and all prismatoid fields proved. -/
def seedPrismatoid : Prismatoid 5 where
  polytope := seed
  fullDimensional := seed_fullDimensional
  lower := seedLowerBase
  upper := seedUpperBase
  distinct := seed_bases_distinct
  parallel := ⟨heightNormal, heightNormal_ne_zero, -1, 1, by norm_num,
    by simpa only [dot_heightNormal] using seed_slab,
    by simpa only [dot_heightNormal] using seedLowerBase_eq,
    by simpa only [dot_heightNormal] using seedUpperBase_eq⟩
  covers := seed_bases_cover

theorem seed_prismatoid_geometry :
    seedPrismatoid.polytope = seed ∧ Nat.card seedPrismatoid.polytope.Vertex = 18 ∧
    Nat.card {v : seedPrismatoid.polytope.Vertex // v.val ∈ seedPrismatoid.lower.val} = 9 ∧
    Nat.card {v : seedPrismatoid.polytope.Vertex // v.val ∈ seedPrismatoid.upper.val} = 9 :=
  ⟨rfl, seed_vertex_count, seed_lower_vertex_count, seed_upper_vertex_count⟩

end Hirsch13
