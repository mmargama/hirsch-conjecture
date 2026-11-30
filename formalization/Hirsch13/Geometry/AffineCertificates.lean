import Hirsch13.Geometry.Hyperplanes
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace Hirsch13.Geometry

def castPoint {d : ℕ} (v : Fin d → ℤ) : Vec d := fun j => (v j : ℝ)

def differenceMinor {n d : ℕ} (p : Fin (n + 1) → Fin d → ℤ)
    (columns : Fin n → Fin d) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => p i.succ (columns j) - p 0 (columns j)

def coordinateProjection {n d : ℕ} (columns : Fin n → Fin d) : Vec d →ₗ[ℝ] Vec n where
  toFun x j := x (columns j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem integer_det_ne_zero_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : M.det ≠ 0) : (M.map (Int.castRingHom ℝ)).det ≠ 0 := by
  have he : (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det M).symm
  rw [he]
  exact_mod_cast hM

/-- Projection to a nonzero square integer minor certifies independence of
the original real difference vectors, hence real affine independence. -/
theorem affineIndependent_of_integer_minor {n d : ℕ}
    (p : Fin (n + 1) → Fin d → ℤ) (columns : Fin n → Fin d)
    (hdet : (differenceMinor p columns).det ≠ 0) :
    AffineIndependent ℝ (fun i => castPoint (p i)) := by
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero
    (integer_det_ne_zero_real (differenceMinor p columns) hdet)
  have hdiff : LinearIndependent ℝ (fun i : Fin n => castPoint (p i.succ) - castPoint (p 0)) := by
    apply LinearIndependent.of_comp (coordinateProjection columns)
    convert hrows using 1
    ext i j
    simp [coordinateProjection, castPoint, differenceMinor, Matrix.map_apply]
  apply (affineIndependent_iff_linearIndependent_vsub ℝ (fun i => castPoint (p i)) 0).mpr
  apply (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))).mp
  simpa [Function.comp_def, finSuccAboveEquiv_apply, Fin.zero_succAbove] using hdiff

end Hirsch13.Geometry
