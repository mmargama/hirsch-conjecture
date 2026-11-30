import Hirsch13.Data.CompletenessChecks.Chunk023
import Hirsch13.Data.CompletenessChecks.Chunk024
import Hirsch13.Data.CompletenessChecks.Chunk025
import Hirsch13.Data.CompletenessChecks.Chunk026
import Hirsch13.Data.CompletenessChecks.Chunk027
import Hirsch13.Data.CompletenessChecks.Chunk028
import Hirsch13.Data.CompletenessChecks.Chunk029
import Hirsch13.Data.CompletenessChecks.Chunk030

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Hirsch13.Data
open Hirsch13.Certificates

theorem firstTwo0203 : ∀ c : Fin 18, (3 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 3, c, d, e] w := by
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
    exact ⟨prefix020304Witness d e, prefix020304Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020305Witness d e, prefix020305Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020306Witness d e, prefix020306Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020307Witness d e, prefix020307Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020308Witness d e, prefix020308Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020309Witness d e, prefix020309Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020310Witness d e, prefix020310Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020311Witness d e, prefix020311Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020312Witness d e, prefix020312Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020313Witness d e, prefix020313Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020314Witness d e, prefix020314Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020315Witness d e, prefix020315Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0204 : ∀ c : Fin 18, (4 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 4, c, d, e] w := by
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
    exact ⟨prefix020405Witness d e, prefix020405Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020406Witness d e, prefix020406Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020407Witness d e, prefix020407Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020408Witness d e, prefix020408Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020409Witness d e, prefix020409Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020410Witness d e, prefix020410Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020411Witness d e, prefix020411Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020412Witness d e, prefix020412Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020413Witness d e, prefix020413Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020414Witness d e, prefix020414Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020415Witness d e, prefix020415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0205 : ∀ c : Fin 18, (5 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 5, c, d, e] w := by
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
    exact ⟨prefix020506Witness d e, prefix020506Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020507Witness d e, prefix020507Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020508Witness d e, prefix020508Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020509Witness d e, prefix020509Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020510Witness d e, prefix020510Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020511Witness d e, prefix020511Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020512Witness d e, prefix020512Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020513Witness d e, prefix020513Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020514Witness d e, prefix020514Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020515Witness d e, prefix020515Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0206 : ∀ c : Fin 18, (6 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 6, c, d, e] w := by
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
    exact ⟨prefix020607Witness d e, prefix020607Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020608Witness d e, prefix020608Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020609Witness d e, prefix020609Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020610Witness d e, prefix020610Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020611Witness d e, prefix020611Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020612Witness d e, prefix020612Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020613Witness d e, prefix020613Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020614Witness d e, prefix020614Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020615Witness d e, prefix020615Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0207 : ∀ c : Fin 18, (7 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 7, c, d, e] w := by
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
    exact ⟨prefix020708Witness d e, prefix020708Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020709Witness d e, prefix020709Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020710Witness d e, prefix020710Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020711Witness d e, prefix020711Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020712Witness d e, prefix020712Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020713Witness d e, prefix020713Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020714Witness d e, prefix020714Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020715Witness d e, prefix020715Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0208 : ∀ c : Fin 18, (8 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 8, c, d, e] w := by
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
    exact ⟨prefix020809Witness d e, prefix020809Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020810Witness d e, prefix020810Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020811Witness d e, prefix020811Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020812Witness d e, prefix020812Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020813Witness d e, prefix020813Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020814Witness d e, prefix020814Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020815Witness d e, prefix020815Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0209 : ∀ c : Fin 18, (9 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 9, c, d, e] w := by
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
    exact ⟨prefix020910Witness d e, prefix020910Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020911Witness d e, prefix020911Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020912Witness d e, prefix020912Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020913Witness d e, prefix020913Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020914Witness d e, prefix020914Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix020915Witness d e, prefix020915Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0210 : ∀ c : Fin 18, (10 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 10, c, d, e] w := by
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
    exact ⟨prefix021011Witness d e, prefix021011Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021012Witness d e, prefix021012Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021013Witness d e, prefix021013Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021014Witness d e, prefix021014Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021015Witness d e, prefix021015Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0211 : ∀ c : Fin 18, (11 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 11, c, d, e] w := by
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
    exact ⟨prefix021112Witness d e, prefix021112Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021113Witness d e, prefix021113Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021114Witness d e, prefix021114Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021115Witness d e, prefix021115Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0212 : ∀ c : Fin 18, (12 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 12, c, d, e] w := by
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
    exact ⟨prefix021213Witness d e, prefix021213Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021214Witness d e, prefix021214Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021215Witness d e, prefix021215Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0213 : ∀ c : Fin 18, (13 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 13, c, d, e] w := by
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
    exact ⟨prefix021314Witness d e, prefix021314Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix021315Witness d e, prefix021315Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0214 : ∀ c : Fin 18, (14 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, 14, c, d, e] w := by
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
    exact ⟨prefix021415Witness d e, prefix021415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem first02 : ∀ b : Fin 18, (2 : Fin 18) < b →
    ∀ c : Fin 18, b < c → ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![2, b, c, d, e] w := by
  intro b hab
  fin_cases b
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · exact firstTwo0203
  · exact firstTwo0204
  · exact firstTwo0205
  · exact firstTwo0206
  · exact firstTwo0207
  · exact firstTwo0208
  · exact firstTwo0209
  · exact firstTwo0210
  · exact firstTwo0211
  · exact firstTwo0212
  · exact firstTwo0213
  · exact firstTwo0214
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
