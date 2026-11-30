import Hirsch13.Data.CompletenessChecks.Chunk013
import Hirsch13.Data.CompletenessChecks.Chunk014
import Hirsch13.Data.CompletenessChecks.Chunk015
import Hirsch13.Data.CompletenessChecks.Chunk016
import Hirsch13.Data.CompletenessChecks.Chunk017
import Hirsch13.Data.CompletenessChecks.Chunk018
import Hirsch13.Data.CompletenessChecks.Chunk019
import Hirsch13.Data.CompletenessChecks.Chunk020
import Hirsch13.Data.CompletenessChecks.Chunk021
import Hirsch13.Data.CompletenessChecks.Chunk022

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Hirsch13.Data
open Hirsch13.Certificates

theorem firstTwo0102 : ∀ c : Fin 18, (2 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 2, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix010203Witness d e, prefix010203Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010204Witness d e, prefix010204Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010205Witness d e, prefix010205Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010206Witness d e, prefix010206Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010207Witness d e, prefix010207Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010208Witness d e, prefix010208Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010209Witness d e, prefix010209Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010210Witness d e, prefix010210Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010211Witness d e, prefix010211Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010212Witness d e, prefix010212Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010213Witness d e, prefix010213Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010214Witness d e, prefix010214Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010215Witness d e, prefix010215Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0103 : ∀ c : Fin 18, (3 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 3, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix010304Witness d e, prefix010304Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010305Witness d e, prefix010305Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010306Witness d e, prefix010306Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010307Witness d e, prefix010307Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010308Witness d e, prefix010308Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010309Witness d e, prefix010309Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010310Witness d e, prefix010310Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010311Witness d e, prefix010311Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010312Witness d e, prefix010312Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010313Witness d e, prefix010313Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010314Witness d e, prefix010314Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010315Witness d e, prefix010315Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0104 : ∀ c : Fin 18, (4 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 4, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix010405Witness d e, prefix010405Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010406Witness d e, prefix010406Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010407Witness d e, prefix010407Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010408Witness d e, prefix010408Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010409Witness d e, prefix010409Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010410Witness d e, prefix010410Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010411Witness d e, prefix010411Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010412Witness d e, prefix010412Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010413Witness d e, prefix010413Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010414Witness d e, prefix010414Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010415Witness d e, prefix010415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0105 : ∀ c : Fin 18, (5 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 5, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix010506Witness d e, prefix010506Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010507Witness d e, prefix010507Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010508Witness d e, prefix010508Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010509Witness d e, prefix010509Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010510Witness d e, prefix010510Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010511Witness d e, prefix010511Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010512Witness d e, prefix010512Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010513Witness d e, prefix010513Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010514Witness d e, prefix010514Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010515Witness d e, prefix010515Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0106 : ∀ c : Fin 18, (6 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 6, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix010607Witness d e, prefix010607Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010608Witness d e, prefix010608Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010609Witness d e, prefix010609Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010610Witness d e, prefix010610Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010611Witness d e, prefix010611Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010612Witness d e, prefix010612Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010613Witness d e, prefix010613Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010614Witness d e, prefix010614Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010615Witness d e, prefix010615Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0107 : ∀ c : Fin 18, (7 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 7, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix010708Witness d e, prefix010708Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010709Witness d e, prefix010709Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010710Witness d e, prefix010710Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010711Witness d e, prefix010711Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010712Witness d e, prefix010712Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010713Witness d e, prefix010713Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010714Witness d e, prefix010714Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010715Witness d e, prefix010715Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0108 : ∀ c : Fin 18, (8 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 8, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix010809Witness d e, prefix010809Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010810Witness d e, prefix010810Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010811Witness d e, prefix010811Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010812Witness d e, prefix010812Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010813Witness d e, prefix010813Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010814Witness d e, prefix010814Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010815Witness d e, prefix010815Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0109 : ∀ c : Fin 18, (9 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 9, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix010910Witness d e, prefix010910Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010911Witness d e, prefix010911Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010912Witness d e, prefix010912Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010913Witness d e, prefix010913Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010914Witness d e, prefix010914Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix010915Witness d e, prefix010915Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0110 : ∀ c : Fin 18, (10 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 10, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix011011Witness d e, prefix011011Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011012Witness d e, prefix011012Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011013Witness d e, prefix011013Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011014Witness d e, prefix011014Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011015Witness d e, prefix011015Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0111 : ∀ c : Fin 18, (11 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 11, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix011112Witness d e, prefix011112Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011113Witness d e, prefix011113Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011114Witness d e, prefix011114Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011115Witness d e, prefix011115Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0112 : ∀ c : Fin 18, (12 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 12, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix011213Witness d e, prefix011213Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011214Witness d e, prefix011214Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011215Witness d e, prefix011215Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0113 : ∀ c : Fin 18, (13 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 13, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix011314Witness d e, prefix011314Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix011315Witness d e, prefix011315Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0114 : ∀ c : Fin 18, (14 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, 14, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix011415Witness d e, prefix011415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem first01 : ∀ b : Fin 18, (1 : Fin 18) < b →
    ∀ c : Fin 18, b < c → ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![1, b, c, d, e] w := by
  intro b hab
  fin_cases b
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · exact firstTwo0102
  · exact firstTwo0103
  · exact firstTwo0104
  · exact firstTwo0105
  · exact firstTwo0106
  · exact firstTwo0107
  · exact firstTwo0108
  · exact firstTwo0109
  · exact firstTwo0110
  · exact firstTwo0111
  · exact firstTwo0112
  · exact firstTwo0113
  · exact firstTwo0114
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega

end Hirsch13.Data
