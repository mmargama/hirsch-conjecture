import Hirsch13.SeedCoordinates
import Hirsch13.Certificates.VertexSoundness
import Hirsch13.Data.VertexChecks

noncomputable section
namespace Hirsch13

def seedVertexEquiv : Fin 18 ≃ seed.Vertex :=
  Certificates.vertexEquivOfExposers Data.vertices Data.exposers Data.all_exposers_valid

theorem seed_input_extreme (i : Fin 18) : seedCoordinates i ∈ seed.carrier.extremePoints ℝ :=
  Certificates.exposer_sound Data.vertices (Data.exposers i) i (Data.all_exposers_valid i)

theorem seedCoordinates_injective : Function.Injective seedCoordinates :=
  Certificates.exposed_input_injective Data.vertices Data.exposers Data.all_exposers_valid

theorem seed_vertex_count : Nat.card seed.Vertex = 18 := by
  simpa using (Nat.card_congr seedVertexEquiv).symm

end Hirsch13
