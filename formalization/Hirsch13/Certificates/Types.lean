import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Basic

/-! Raw finite certificates, with no assumed soundness or geometric proof fields. -/
namespace Hirsch13.Certificates

abbrev IntVec := Fin 5 → ℤ
abbrev Vertices := Fin 18 → IntVec

structure FacetCertificate where
  members : Finset (Fin 18)
  normal : IntVec
  offset : ℤ
  basis : Fin 5 → Fin 18
  columns : Fin 4 → Fin 5
  minor : ℤ

structure FullDimensionCertificate where
  indices : Fin 6 → Fin 18
  determinant : ℤ

inductive FiveWitness where
  | covered (facet : Fin 164)
  | crossing (normal : IntVec) (offset : ℤ) (lo hi : Fin 18)

structure FiveRecord where
  indices : Fin 5 → Fin 18
  witness : FiveWitness

end Hirsch13.Certificates
