import Hirsch13.Data.CompletenessChecks.First00
import Hirsch13.Data.CompletenessChecks.First01
import Hirsch13.Data.CompletenessChecks.First02
import Hirsch13.Data.CompletenessChecks.First03
import Hirsch13.Data.CompletenessChecks.First04
import Hirsch13.Data.CompletenessChecks.First05
import Hirsch13.Data.CompletenessChecks.First06
import Hirsch13.Data.CompletenessChecks.First07
import Hirsch13.Data.CompletenessChecks.First08
import Hirsch13.Data.CompletenessChecks.First09
import Hirsch13.Data.CompletenessChecks.First10
import Hirsch13.Data.CompletenessChecks.First11
import Hirsch13.Data.CompletenessChecks.First12
import Hirsch13.Data.CompletenessChecks.First13

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Hirsch13.Data
open Hirsch13.Certificates

theorem all_increasing_five_cases : ∀ a b : Fin 18, a < b →
    ∀ c : Fin 18, b < c → ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![a, b, c, d, e] w := by
  intro a
  fin_cases a
  · exact first00
  · exact first01
  · exact first02
  · exact first03
  · exact first04
  · exact first05
  · exact first06
  · exact first07
  · exact first08
  · exact first09
  · exact first10
  · exact first11
  · exact first12
  · exact first13
  · intro b hab c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro b hab c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro b hab c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro b hab c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega

end Hirsch13.Data
