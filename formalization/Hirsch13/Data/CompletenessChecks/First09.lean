import Hirsch13.Data.CompletenessChecks.Chunk045
import Hirsch13.Data.CompletenessChecks.Chunk046

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Hirsch13.Data
open Hirsch13.Certificates

theorem firstTwo0910 : ∀ c : Fin 18, (10 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![9, 10, c, d, e] w := by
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
    exact ⟨prefix091011Witness d e, prefix091011Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091012Witness d e, prefix091012Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091013Witness d e, prefix091013Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091014Witness d e, prefix091014Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091015Witness d e, prefix091015Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0911 : ∀ c : Fin 18, (11 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![9, 11, c, d, e] w := by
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
    exact ⟨prefix091112Witness d e, prefix091112Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091113Witness d e, prefix091113Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091114Witness d e, prefix091114Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091115Witness d e, prefix091115Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0912 : ∀ c : Fin 18, (12 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![9, 12, c, d, e] w := by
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
    exact ⟨prefix091213Witness d e, prefix091213Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091214Witness d e, prefix091214Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091215Witness d e, prefix091215Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0913 : ∀ c : Fin 18, (13 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![9, 13, c, d, e] w := by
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
    exact ⟨prefix091314Witness d e, prefix091314Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix091315Witness d e, prefix091315Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0914 : ∀ c : Fin 18, (14 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![9, 14, c, d, e] w := by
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
    exact ⟨prefix091415Witness d e, prefix091415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem first09 : ∀ b : Fin 18, (9 : Fin 18) < b →
    ∀ c : Fin 18, b < c → ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![9, b, c, d, e] w := by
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
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · exact firstTwo0910
  · exact firstTwo0911
  · exact firstTwo0912
  · exact firstTwo0913
  · exact firstTwo0914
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
