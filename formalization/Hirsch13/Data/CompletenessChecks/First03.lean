import Hirsch13.Data.CompletenessChecks.Chunk030
import Hirsch13.Data.CompletenessChecks.Chunk031
import Hirsch13.Data.CompletenessChecks.Chunk032
import Hirsch13.Data.CompletenessChecks.Chunk033
import Hirsch13.Data.CompletenessChecks.Chunk034
import Hirsch13.Data.CompletenessChecks.Chunk035

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Hirsch13.Data
open Hirsch13.Certificates

theorem firstTwo0304 : ∀ c : Fin 18, (4 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 4, c, d, e] w := by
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
    exact ⟨prefix030405Witness d e, prefix030405Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030406Witness d e, prefix030406Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030407Witness d e, prefix030407Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030408Witness d e, prefix030408Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030409Witness d e, prefix030409Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030410Witness d e, prefix030410Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030411Witness d e, prefix030411Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030412Witness d e, prefix030412Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030413Witness d e, prefix030413Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030414Witness d e, prefix030414Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030415Witness d e, prefix030415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0305 : ∀ c : Fin 18, (5 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 5, c, d, e] w := by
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
    exact ⟨prefix030506Witness d e, prefix030506Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030507Witness d e, prefix030507Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030508Witness d e, prefix030508Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030509Witness d e, prefix030509Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030510Witness d e, prefix030510Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030511Witness d e, prefix030511Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030512Witness d e, prefix030512Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030513Witness d e, prefix030513Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030514Witness d e, prefix030514Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030515Witness d e, prefix030515Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0306 : ∀ c : Fin 18, (6 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 6, c, d, e] w := by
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
    exact ⟨prefix030607Witness d e, prefix030607Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030608Witness d e, prefix030608Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030609Witness d e, prefix030609Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030610Witness d e, prefix030610Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030611Witness d e, prefix030611Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030612Witness d e, prefix030612Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030613Witness d e, prefix030613Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030614Witness d e, prefix030614Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030615Witness d e, prefix030615Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0307 : ∀ c : Fin 18, (7 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 7, c, d, e] w := by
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
    exact ⟨prefix030708Witness d e, prefix030708Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030709Witness d e, prefix030709Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030710Witness d e, prefix030710Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030711Witness d e, prefix030711Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030712Witness d e, prefix030712Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030713Witness d e, prefix030713Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030714Witness d e, prefix030714Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030715Witness d e, prefix030715Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0308 : ∀ c : Fin 18, (8 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 8, c, d, e] w := by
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
    exact ⟨prefix030809Witness d e, prefix030809Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030810Witness d e, prefix030810Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030811Witness d e, prefix030811Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030812Witness d e, prefix030812Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030813Witness d e, prefix030813Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030814Witness d e, prefix030814Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030815Witness d e, prefix030815Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0309 : ∀ c : Fin 18, (9 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 9, c, d, e] w := by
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
    exact ⟨prefix030910Witness d e, prefix030910Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030911Witness d e, prefix030911Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030912Witness d e, prefix030912Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030913Witness d e, prefix030913Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030914Witness d e, prefix030914Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix030915Witness d e, prefix030915Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0310 : ∀ c : Fin 18, (10 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 10, c, d, e] w := by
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
    exact ⟨prefix031011Witness d e, prefix031011Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031012Witness d e, prefix031012Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031013Witness d e, prefix031013Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031014Witness d e, prefix031014Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031015Witness d e, prefix031015Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0311 : ∀ c : Fin 18, (11 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 11, c, d, e] w := by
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
    exact ⟨prefix031112Witness d e, prefix031112Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031113Witness d e, prefix031113Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031114Witness d e, prefix031114Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031115Witness d e, prefix031115Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0312 : ∀ c : Fin 18, (12 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 12, c, d, e] w := by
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
    exact ⟨prefix031213Witness d e, prefix031213Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031214Witness d e, prefix031214Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031215Witness d e, prefix031215Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0313 : ∀ c : Fin 18, (13 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 13, c, d, e] w := by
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
    exact ⟨prefix031314Witness d e, prefix031314Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix031315Witness d e, prefix031315Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0314 : ∀ c : Fin 18, (14 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, 14, c, d, e] w := by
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
    exact ⟨prefix031415Witness d e, prefix031415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem first03 : ∀ b : Fin 18, (3 : Fin 18) < b →
    ∀ c : Fin 18, b < c → ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![3, b, c, d, e] w := by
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
  · exact firstTwo0304
  · exact firstTwo0305
  · exact firstTwo0306
  · exact firstTwo0307
  · exact firstTwo0308
  · exact firstTwo0309
  · exact firstTwo0310
  · exact firstTwo0311
  · exact firstTwo0312
  · exact firstTwo0313
  · exact firstTwo0314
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
