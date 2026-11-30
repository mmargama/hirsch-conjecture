import Hirsch13.Data.Facets
import Mathlib.Data.Fintype.Pi

namespace Hirsch13.Data
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem negativeBase_normal : (facets negativeBase).normal = ![0, 0, 0, 0, -1] := by decide
theorem positiveBase_normal : (facets positiveBase).normal = ![0, 0, 0, 0, 1] := by decide
theorem negativeBase_offset : (facets negativeBase).offset = 1 := by decide
theorem positiveBase_offset : (facets positiveBase).offset = 1 := by decide

theorem input_heights : ∀ i, vertices i 4 = -1 ∨ vertices i 4 = 1 := by decide
theorem input_height_bounds : ∀ i, (-1 : ℤ) ≤ vertices i 4 ∧ vertices i 4 ≤ 1 := by
  decide

end Hirsch13.Data
