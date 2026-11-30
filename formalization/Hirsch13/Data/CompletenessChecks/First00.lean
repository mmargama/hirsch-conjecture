import Hirsch13.Data.CompletenessChecks.Chunk000
import Hirsch13.Data.CompletenessChecks.Chunk001
import Hirsch13.Data.CompletenessChecks.Chunk002
import Hirsch13.Data.CompletenessChecks.Chunk003
import Hirsch13.Data.CompletenessChecks.Chunk004
import Hirsch13.Data.CompletenessChecks.Chunk005
import Hirsch13.Data.CompletenessChecks.Chunk006
import Hirsch13.Data.CompletenessChecks.Chunk007
import Hirsch13.Data.CompletenessChecks.Chunk008
import Hirsch13.Data.CompletenessChecks.Chunk009
import Hirsch13.Data.CompletenessChecks.Chunk010
import Hirsch13.Data.CompletenessChecks.Chunk011
import Hirsch13.Data.CompletenessChecks.Chunk012

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Hirsch13.Data
open Hirsch13.Certificates

theorem firstTwo0001 : ∀ c : Fin 18, (1 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 1, c, d, e] w := by
  intro c hbc
  fin_cases c
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    exact ⟨prefix000102Witness d e, prefix000102Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000103Witness d e, prefix000103Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000104Witness d e, prefix000104Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000105Witness d e, prefix000105Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000106Witness d e, prefix000106Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000107Witness d e, prefix000107Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000108Witness d e, prefix000108Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000109Witness d e, prefix000109Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000110Witness d e, prefix000110Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000111Witness d e, prefix000111Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000112Witness d e, prefix000112Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000113Witness d e, prefix000113Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000114Witness d e, prefix000114Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000115Witness d e, prefix000115Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0002 : ∀ c : Fin 18, (2 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 2, c, d, e] w := by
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
    exact ⟨prefix000203Witness d e, prefix000203Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000204Witness d e, prefix000204Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000205Witness d e, prefix000205Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000206Witness d e, prefix000206Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000207Witness d e, prefix000207Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000208Witness d e, prefix000208Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000209Witness d e, prefix000209Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000210Witness d e, prefix000210Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000211Witness d e, prefix000211Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000212Witness d e, prefix000212Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000213Witness d e, prefix000213Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000214Witness d e, prefix000214Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000215Witness d e, prefix000215Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0003 : ∀ c : Fin 18, (3 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 3, c, d, e] w := by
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
    exact ⟨prefix000304Witness d e, prefix000304Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000305Witness d e, prefix000305Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000306Witness d e, prefix000306Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000307Witness d e, prefix000307Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000308Witness d e, prefix000308Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000309Witness d e, prefix000309Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000310Witness d e, prefix000310Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000311Witness d e, prefix000311Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000312Witness d e, prefix000312Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000313Witness d e, prefix000313Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000314Witness d e, prefix000314Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000315Witness d e, prefix000315Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0004 : ∀ c : Fin 18, (4 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 4, c, d, e] w := by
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
    exact ⟨prefix000405Witness d e, prefix000405Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000406Witness d e, prefix000406Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000407Witness d e, prefix000407Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000408Witness d e, prefix000408Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000409Witness d e, prefix000409Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000410Witness d e, prefix000410Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000411Witness d e, prefix000411Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000412Witness d e, prefix000412Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000413Witness d e, prefix000413Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000414Witness d e, prefix000414Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000415Witness d e, prefix000415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0005 : ∀ c : Fin 18, (5 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 5, c, d, e] w := by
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
    exact ⟨prefix000506Witness d e, prefix000506Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000507Witness d e, prefix000507Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000508Witness d e, prefix000508Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000509Witness d e, prefix000509Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000510Witness d e, prefix000510Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000511Witness d e, prefix000511Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000512Witness d e, prefix000512Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000513Witness d e, prefix000513Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000514Witness d e, prefix000514Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000515Witness d e, prefix000515Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0006 : ∀ c : Fin 18, (6 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 6, c, d, e] w := by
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
    exact ⟨prefix000607Witness d e, prefix000607Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000608Witness d e, prefix000608Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000609Witness d e, prefix000609Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000610Witness d e, prefix000610Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000611Witness d e, prefix000611Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000612Witness d e, prefix000612Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000613Witness d e, prefix000613Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000614Witness d e, prefix000614Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000615Witness d e, prefix000615Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0007 : ∀ c : Fin 18, (7 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 7, c, d, e] w := by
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
    exact ⟨prefix000708Witness d e, prefix000708Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000709Witness d e, prefix000709Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000710Witness d e, prefix000710Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000711Witness d e, prefix000711Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000712Witness d e, prefix000712Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000713Witness d e, prefix000713Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000714Witness d e, prefix000714Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000715Witness d e, prefix000715Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0008 : ∀ c : Fin 18, (8 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 8, c, d, e] w := by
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
    exact ⟨prefix000809Witness d e, prefix000809Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000810Witness d e, prefix000810Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000811Witness d e, prefix000811Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000812Witness d e, prefix000812Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000813Witness d e, prefix000813Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000814Witness d e, prefix000814Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000815Witness d e, prefix000815Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0009 : ∀ c : Fin 18, (9 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 9, c, d, e] w := by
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
    exact ⟨prefix000910Witness d e, prefix000910Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000911Witness d e, prefix000911Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000912Witness d e, prefix000912Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000913Witness d e, prefix000913Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000914Witness d e, prefix000914Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix000915Witness d e, prefix000915Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0010 : ∀ c : Fin 18, (10 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 10, c, d, e] w := by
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
    exact ⟨prefix001011Witness d e, prefix001011Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001012Witness d e, prefix001012Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001013Witness d e, prefix001013Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001014Witness d e, prefix001014Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001015Witness d e, prefix001015Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0011 : ∀ c : Fin 18, (11 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 11, c, d, e] w := by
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
    exact ⟨prefix001112Witness d e, prefix001112Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001113Witness d e, prefix001113Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001114Witness d e, prefix001114Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001115Witness d e, prefix001115Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0012 : ∀ c : Fin 18, (12 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 12, c, d, e] w := by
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
    exact ⟨prefix001213Witness d e, prefix001213Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001214Witness d e, prefix001214Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001215Witness d e, prefix001215Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0013 : ∀ c : Fin 18, (13 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 13, c, d, e] w := by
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
    exact ⟨prefix001314Witness d e, prefix001314Checked d hcd e hde⟩
  · intro d hcd e hde
    exact ⟨prefix001315Witness d e, prefix001315Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem firstTwo0014 : ∀ c : Fin 18, (14 : Fin 18) < c →
    ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, 14, c, d, e] w := by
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
    exact ⟨prefix001415Witness d e, prefix001415Checked d hcd e hde⟩
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · intro d hcd e hde
    simp only [Fin.lt_def] at *
    omega

theorem first00 : ∀ b : Fin 18, (0 : Fin 18) < b →
    ∀ c : Fin 18, b < c → ∀ d : Fin 18, c < d → ∀ e : Fin 18, d < e →
    ∃ w, ValidFiveCase vertices facets ![0, b, c, d, e] w := by
  intro b hab
  fin_cases b
  · intro c hbc d hcd e hde
    simp only [Fin.lt_def] at *
    omega
  · exact firstTwo0001
  · exact firstTwo0002
  · exact firstTwo0003
  · exact firstTwo0004
  · exact firstTwo0005
  · exact firstTwo0006
  · exact firstTwo0007
  · exact firstTwo0008
  · exact firstTwo0009
  · exact firstTwo0010
  · exact firstTwo0011
  · exact firstTwo0012
  · exact firstTwo0013
  · exact firstTwo0014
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
