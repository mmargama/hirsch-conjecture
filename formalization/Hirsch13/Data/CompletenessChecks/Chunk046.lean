import Hirsch13.Certificates.FiveCases
import Hirsch13.Data.Facets

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Hirsch13.Data
open Hirsch13.Certificates

def prefix091113TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091113Table : Array FiveWitness :=
  prefix091113TablePart0

def prefix091113Witness (d e : Fin 18) : FiveWitness :=
  (prefix091113Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091113Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 11, 13, d, e] (prefix091113Witness d e) := by decide

def prefix091114TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091114Table : Array FiveWitness :=
  prefix091114TablePart0

def prefix091114Witness (d e : Fin 18) : FiveWitness :=
  (prefix091114Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091114Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 11, 14, d, e] (prefix091114Witness d e) := by decide

def prefix091115TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix091115Table : Array FiveWitness :=
  prefix091115TablePart0

def prefix091115Witness (d e : Fin 18) : FiveWitness :=
  (prefix091115Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091115Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 11, 15, d, e] (prefix091115Witness d e) := by decide

def prefix091213TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091213Table : Array FiveWitness :=
  prefix091213TablePart0

def prefix091213Witness (d e : Fin 18) : FiveWitness :=
  (prefix091213Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091213Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 12, 13, d, e] (prefix091213Witness d e) := by decide

def prefix091214TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091214Table : Array FiveWitness :=
  prefix091214TablePart0

def prefix091214Witness (d e : Fin 18) : FiveWitness :=
  (prefix091214Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091214Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 12, 14, d, e] (prefix091214Witness d e) := by decide

def prefix091215TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix091215Table : Array FiveWitness :=
  prefix091215TablePart0

def prefix091215Witness (d e : Fin 18) : FiveWitness :=
  (prefix091215Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091215Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 12, 15, d, e] (prefix091215Witness d e) := by decide

def prefix091314TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091314Table : Array FiveWitness :=
  prefix091314TablePart0

def prefix091314Witness (d e : Fin 18) : FiveWitness :=
  (prefix091314Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091314Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 13, 14, d, e] (prefix091314Witness d e) := by decide

def prefix091315TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix091315Table : Array FiveWitness :=
  prefix091315TablePart0

def prefix091315Witness (d e : Fin 18) : FiveWitness :=
  (prefix091315Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091315Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 13, 15, d, e] (prefix091315Witness d e) := by decide

def prefix091415TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix091415Table : Array FiveWitness :=
  prefix091415TablePart0

def prefix091415Witness (d e : Fin 18) : FiveWitness :=
  (prefix091415Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091415Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 14, 15, d, e] (prefix091415Witness d e) := by decide

def prefix101112TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix101112Table : Array FiveWitness :=
  prefix101112TablePart0

def prefix101112Witness (d e : Fin 18) : FiveWitness :=
  (prefix101112Table[(Nat.choose 5 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101112Checked : ∀ d : Fin 18, (12 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 11, 12, d, e] (prefix101112Witness d e) := by decide

def prefix101113TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix101113Table : Array FiveWitness :=
  prefix101113TablePart0

def prefix101113Witness (d e : Fin 18) : FiveWitness :=
  (prefix101113Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101113Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 11, 13, d, e] (prefix101113Witness d e) := by decide

def prefix101114TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix101114Table : Array FiveWitness :=
  prefix101114TablePart0

def prefix101114Witness (d e : Fin 18) : FiveWitness :=
  (prefix101114Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101114Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 11, 14, d, e] (prefix101114Witness d e) := by decide

def prefix101115TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix101115Table : Array FiveWitness :=
  prefix101115TablePart0

def prefix101115Witness (d e : Fin 18) : FiveWitness :=
  (prefix101115Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101115Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 11, 15, d, e] (prefix101115Witness d e) := by decide

def prefix101213TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix101213Table : Array FiveWitness :=
  prefix101213TablePart0

def prefix101213Witness (d e : Fin 18) : FiveWitness :=
  (prefix101213Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101213Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 12, 13, d, e] (prefix101213Witness d e) := by decide

def prefix101214TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix101214Table : Array FiveWitness :=
  prefix101214TablePart0

def prefix101214Witness (d e : Fin 18) : FiveWitness :=
  (prefix101214Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101214Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 12, 14, d, e] (prefix101214Witness d e) := by decide

def prefix101215TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix101215Table : Array FiveWitness :=
  prefix101215TablePart0

def prefix101215Witness (d e : Fin 18) : FiveWitness :=
  (prefix101215Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101215Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 12, 15, d, e] (prefix101215Witness d e) := by decide

def prefix101314TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix101314Table : Array FiveWitness :=
  prefix101314TablePart0

def prefix101314Witness (d e : Fin 18) : FiveWitness :=
  (prefix101314Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101314Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 13, 14, d, e] (prefix101314Witness d e) := by decide

def prefix101315TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix101315Table : Array FiveWitness :=
  prefix101315TablePart0

def prefix101315Witness (d e : Fin 18) : FiveWitness :=
  (prefix101315Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101315Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 13, 15, d, e] (prefix101315Witness d e) := by decide

def prefix101415TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix101415Table : Array FiveWitness :=
  prefix101415TablePart0

def prefix101415Witness (d e : Fin 18) : FiveWitness :=
  (prefix101415Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix101415Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![10, 14, 15, d, e] (prefix101415Witness d e) := by decide

def prefix111213TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix111213Table : Array FiveWitness :=
  prefix111213TablePart0

def prefix111213Witness (d e : Fin 18) : FiveWitness :=
  (prefix111213Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix111213Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![11, 12, 13, d, e] (prefix111213Witness d e) := by decide

def prefix111214TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix111214Table : Array FiveWitness :=
  prefix111214TablePart0

def prefix111214Witness (d e : Fin 18) : FiveWitness :=
  (prefix111214Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix111214Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![11, 12, 14, d, e] (prefix111214Witness d e) := by decide

def prefix111215TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix111215Table : Array FiveWitness :=
  prefix111215TablePart0

def prefix111215Witness (d e : Fin 18) : FiveWitness :=
  (prefix111215Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix111215Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![11, 12, 15, d, e] (prefix111215Witness d e) := by decide

def prefix111314TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix111314Table : Array FiveWitness :=
  prefix111314TablePart0

def prefix111314Witness (d e : Fin 18) : FiveWitness :=
  (prefix111314Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix111314Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![11, 13, 14, d, e] (prefix111314Witness d e) := by decide

def prefix111315TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix111315Table : Array FiveWitness :=
  prefix111315TablePart0

def prefix111315Witness (d e : Fin 18) : FiveWitness :=
  (prefix111315Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix111315Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![11, 13, 15, d, e] (prefix111315Witness d e) := by decide

def prefix111415TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix111415Table : Array FiveWitness :=
  prefix111415TablePart0

def prefix111415Witness (d e : Fin 18) : FiveWitness :=
  (prefix111415Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix111415Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![11, 14, 15, d, e] (prefix111415Witness d e) := by decide

def prefix121314TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix121314Table : Array FiveWitness :=
  prefix121314TablePart0

def prefix121314Witness (d e : Fin 18) : FiveWitness :=
  (prefix121314Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix121314Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![12, 13, 14, d, e] (prefix121314Witness d e) := by decide

def prefix121315TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix121315Table : Array FiveWitness :=
  prefix121315TablePart0

def prefix121315Witness (d e : Fin 18) : FiveWitness :=
  (prefix121315Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix121315Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![12, 13, 15, d, e] (prefix121315Witness d e) := by decide

def prefix121415TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix121415Table : Array FiveWitness :=
  prefix121415TablePart0

def prefix121415Witness (d e : Fin 18) : FiveWitness :=
  (prefix121415Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix121415Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![12, 14, 15, d, e] (prefix121415Witness d e) := by decide

def prefix131415TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix131415Table : Array FiveWitness :=
  prefix131415TablePart0

def prefix131415Witness (d e : Fin 18) : FiveWitness :=
  (prefix131415Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix131415Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![13, 14, 15, d, e] (prefix131415Witness d e) := by decide

end Hirsch13.Data
