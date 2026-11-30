import Hirsch13.Certificates.Types
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Hirsch13.Certificates
open scoped BigOperators

def intDot (a b : IntVec) : ℤ := ∑ j, a j * b j

def facetMinor (V : Vertices) (f : FacetCertificate) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => V (f.basis i.succ) (f.columns j) - V (f.basis 0) (f.columns j)

def fullMinor (V : Vertices) (f : FullDimensionCertificate) : Matrix (Fin 5) (Fin 5) ℤ :=
  fun i j => V (f.indices i.succ) j - V (f.indices 0) j

def ValidFacet (V : Vertices) (f : FacetCertificate) : Prop :=
  f.normal ≠ 0 ∧
  (∀ i, intDot f.normal (V i) ≤ f.offset ∧
    (intDot f.normal (V i) = f.offset ↔ i ∈ f.members)) ∧
  (∀ j, f.basis j ∈ f.members) ∧
  (facetMinor V f).det = f.minor ∧ f.minor ≠ 0

instance (V : Vertices) (f : FacetCertificate) : Decidable (ValidFacet V f) := by
  unfold ValidFacet
  infer_instance

def ValidFullDimension (V : Vertices) (f : FullDimensionCertificate) : Prop :=
  (fullMinor V f).det = f.determinant ∧ f.determinant ≠ 0

instance (V : Vertices) (f : FullDimensionCertificate) : Decidable (ValidFullDimension V f) := by
  unfold ValidFullDimension
  infer_instance

end Hirsch13.Certificates
