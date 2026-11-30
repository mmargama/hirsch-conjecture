import Hirsch13.Polar.FiniteHull
import Hirsch13.Geometry.VertexExposers

noncomputable section

namespace Hirsch13.Polar

/-- Ordinary bipolarity for a finite real hull containing zero, derived from
strict separation of a point from the compact convex hull. -/
theorem ordinary_bipolar {d : ℕ} (P : Polytope d) (h0 : (0 : Vec d) ∈ P.carrier) :
    ordinaryPolar (ordinaryPolar P.carrier) = P.carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hxp
    obtain ⟨f,c,hlt,hcx⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (P.generators : Set (Vec d))) P.carrier_isCompact.isClosed hxp
    have hc : 0 < c := by simpa using hlt 0 h0
    let y := c⁻¹ • normalOfLinear f.toLinearMap
    have hdot : ∀ z : Vec d, dot z y = f z / c := by
      intro z
      rw [dot_comm]
      change dot (c⁻¹ • normalOfLinear f.toLinearMap) z = f z / c
      calc
        _ = c⁻¹ * dot (normalOfLinear f.toLinearMap) z := by simp [dot, Finset.mul_sum, mul_assoc]
        _ = _ := by rw [dot_normalOfLinear, div_eq_mul_inv, mul_comm]; rfl
    have hy : y ∈ ordinaryPolar P.carrier := by
      intro z hz
      rw [hdot]
      exact (div_le_iff₀ hc).mpr (by simpa using (hlt z hz).le)
    have hh := hx y hy
    rw [dot_comm, hdot] at hh
    have hh' := (div_le_iff₀ hc).mp hh
    linarith
  · intro x hx y hy
    rw [dot_comm]
    exact hy x hx

end Hirsch13.Polar

namespace Hirsch13.Polar

theorem ordinaryPolarPolytope_zero_interior {d : ℕ} (P : Polytope d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) :
    (0 : Vec d) ∈ interior (ordinaryPolarPolytope P h0).carrier := by
  rw [ordinaryPolarPolytope_carrier]
  exact zero_mem_interior_ordinaryPolar P

theorem ordinaryPolarPolytope_bipolar_carrier {d : ℕ} (P : Polytope d)
    (h0 : (0 : Vec d) ∈ interior P.carrier) :
    (ordinaryPolarPolytope (ordinaryPolarPolytope P h0)
      (ordinaryPolarPolytope_zero_interior P h0)).carrier = P.carrier := by
  rw [ordinaryPolarPolytope_carrier, ordinaryPolarPolytope_carrier,
    ordinary_bipolar P (interior_subset h0)]

end Hirsch13.Polar
