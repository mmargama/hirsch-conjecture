import Hirsch13.Data.Facets
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

set_option maxRecDepth 8192
namespace Hirsch13.Data

/-- An integer potential on the catalogue, indexed in the witness order. -/
private def widthLabelTable : Array ℕ := #[
  0, 1, 1, 2, 3, 3, 2, 1, 3, 2, 3, 2, 4, 4, 4, 3, 3, 4, 1, 2,
  2, 1, 2, 2, 1, 2, 3, 2, 3, 2, 2, 2, 3, 3, 2, 3, 4, 4, 4, 4,
  3, 1, 1, 1, 3, 2, 3, 2, 4, 3, 4, 4, 3, 4, 4, 4, 1, 1, 5, 6,
  6, 5, 5, 6, 5, 5, 5, 1, 1, 2, 3, 2, 3, 1, 1, 2, 3, 3, 2, 3,
  4, 4, 3, 4, 4, 3, 3, 1, 2, 2, 2, 2, 1, 1, 2, 3, 3, 2, 3, 4,
  3, 4, 4, 3, 3, 4, 5, 5, 1, 2, 3, 3, 2, 3, 2, 3, 2, 4, 3, 4,
  3, 3, 4, 4, 3, 1, 2, 2, 3, 2, 3, 2, 4, 4, 3, 3, 3, 4, 4, 3,
  5, 5, 2, 3, 3, 2, 3, 4, 4, 4, 4, 3, 4, 4, 5, 6, 5, 6, 5, 5,
  6, 5, 5, 6
]

def labels (i : Fin 164) : ℕ := widthLabelTable[i.val]?.getD 0

def WidthRow (i : Fin 164) : Prop :=
  ∀ j : Fin 164, labels j ≤ labels i + 1 ∨ ((facets i).members ∩ (facets j).members).card ≠ 4

instance (i : Fin 164) : Decidable (WidthRow i) :=
  inferInstanceAs (Decidable (∀ j : Fin 164, labels j ≤ labels i + 1 ∨
    ((facets i).members ∩ (facets j).members).card ≠ 4))

theorem positive_base_label : labels positiveBase = 0 := by decide
theorem negative_base_label : labels negativeBase = 6 := by decide

end Hirsch13.Data
