import Hirsch13.SeedDistance

noncomputable section
namespace Hirsch13
open Geometry Certificates

/-- The exact supplied real hull, its geometric bases and its attained width. -/
theorem seed_prismatoid_width_six :
    seed.FullDimensional ∧ Nat.card seed.Vertex = 18 ∧
    seedPrismatoid.polytope = seed ∧
    seedPrismatoid.lower.val = seed.carrier ∩ {x | x 4 = -1} ∧
    seedPrismatoid.upper.val = seed.carrier ∩ {x | x 4 = 1} ∧
    Nat.card {v : seed.Vertex // v.val ∈ seedLowerBase.val} = 9 ∧
    Nat.card {v : seed.Vertex // v.val ∈ seedUpperBase.val} = 9 ∧
    seedPrismatoid.WidthExactly 6 :=
  ⟨seed_fullDimensional, seed_vertex_count, rfl, seedLowerBase_eq, seedUpperBase_eq,
    seed_lower_vertex_count, seed_upper_vertex_count, seed_width_exactly_six⟩

theorem seed_width_at_least_six : seedPrismatoid.WidthAtLeast 6 :=
  ⟨seed_bases_reachable, seed_base_walk_lower⟩

end Hirsch13
