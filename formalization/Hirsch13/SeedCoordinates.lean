import Hirsch13.Geometry.Definitions
import Hirsch13.Data.Vertices

noncomputable section
namespace Hirsch13

/-- Explicit cast of all 90 preserved integer entries into real space. -/
def seedCoordinates (i : Fin 18) : Vec 5 := fun j => (Data.vertices i j : ℝ)

/-- The real hull, with no geometric certificate fields assumed. -/
def seed : Polytope 5 := by
  classical
  exact ⟨Finset.univ.image seedCoordinates⟩

end Hirsch13
