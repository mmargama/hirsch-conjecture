import Hirsch13.Data.CompletenessChecks.Chunk042
import Hirsch13.Data.CompletenessChecks.Chunk043
import Hirsch13.Data.CompletenessChecks.Chunk044

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Hirsch13.Data
open Hirsch13.Certificates

theorem firstTwo0607 : ∀ c : Fin 18, (7 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![6, 7, c, d, e] w := by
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
    exact ⟨prefix060708Witness d e, prefix060708Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060709Witness d e, prefix060709Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060710Witness d e, prefix060710Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060711Witness d e, prefix060711Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060712Witness d e, prefix060712Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060713Witness d e, prefix060713Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060714Witness d e, prefix060714Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060715Witness d e, prefix060715Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0608 : ∀ c : Fin 18, (8 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![6, 8, c, d, e] w := by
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
    exact ⟨prefix060809Witness d e, prefix060809Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060810Witness d e, prefix060810Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060811Witness d e, prefix060811Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060812Witness d e, prefix060812Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060813Witness d e, prefix060813Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060814Witness d e, prefix060814Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060815Witness d e, prefix060815Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0609 : ∀ c : Fin 18, (9 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![6, 9, c, d, e] w := by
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
    exact ⟨prefix060910Witness d e, prefix060910Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060911Witness d e, prefix060911Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060912Witness d e, prefix060912Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060913Witness d e, prefix060913Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060914Witness d e, prefix060914Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix060915Witness d e, prefix060915Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0610 : ∀ c : Fin 18, (10 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![6, 10, c, d, e] w := by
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
    exact ⟨prefix061011Witness d e, prefix061011Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061012Witness d e, prefix061012Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061013Witness d e, prefix061013Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061014Witness d e, prefix061014Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061015Witness d e, prefix061015Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0611 : ∀ c : Fin 18, (11 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![6, 11, c, d, e] w := by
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
    exact ⟨prefix061112Witness d e, prefix061112Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061113Witness d e, prefix061113Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061114Witness d e, prefix061114Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061115Witness d e, prefix061115Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0612 : ∀ c : Fin 18, (12 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![6, 12, c, d, e] w := by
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
    exact ⟨prefix061213Witness d e, prefix061213Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061214Witness d e, prefix061214Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061215Witness d e, prefix061215Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0613 : ∀ c : Fin 18, (13 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![6, 13, c, d, e] w := by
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
    exact ⟨prefix061314Witness d e, prefix061314Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix061315Witness d e, prefix061315Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0614 : ∀ c : Fin 18, (14 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![6, 14, c, d, e] w := by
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
    exact ⟨prefix061415Witness d e, prefix061415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem first06 : ∀ b : Fin 18, (6 : Fin 18) < b →
    ∀ c : Fin 18, b < c → ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![6, b, c, d, e] w := by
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
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · exact firstTwo0607
  · exact firstTwo0608
  · exact firstTwo0609
  · exact firstTwo0610
  · exact firstTwo0611
  · exact firstTwo0612
  · exact firstTwo0613
  · exact firstTwo0614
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
