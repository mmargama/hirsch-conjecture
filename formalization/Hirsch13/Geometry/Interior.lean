import Hirsch13.Geometry.Definitions
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

namespace Hirsch13.Geometry

theorem interior_nonempty_of_fullDimensional {d : ℕ} (P : Polytope d)
    (hP : P.FullDimensional) : (interior P.carrier).Nonempty :=
  (convex_convexHull ℝ (P.generators : Set (Vec d))).interior_nonempty_iff_affineSpan_eq_top.mpr hP

end Hirsch13.Geometry
