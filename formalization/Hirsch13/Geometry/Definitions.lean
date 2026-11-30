import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Real geometric semantics. Certificate tables are not imported here. -/
noncomputable section
open scoped BigOperators
namespace Hirsch13

abbrev Vec (d : ℕ) := Fin d → ℝ

def dot {d : ℕ} (a x : Vec d) : ℝ := ∑ i, a i * x i

/-- The stored finite set generates a hull; its elements need not be vertices. -/
structure Polytope (d : ℕ) where
  generators : Finset (Vec d)

namespace Polytope
variable {d : ℕ}

def carrier (P : Polytope d) : Set (Vec d) := convexHull ℝ (P.generators : Set (Vec d))

def FullDimensional (P : Polytope d) : Prop := affineSpan ℝ P.carrier = ⊤

def Vertex (P : Polytope d) := {x : Vec d // x ∈ P.carrier.extremePoints ℝ}

/-- Nonemptiness is explicit: the empty set has no geometric dimension here. -/
def IsFaceDim (P : Polytope d) (k : ℕ) (F : Set (Vec d)) : Prop :=
  F.Nonempty ∧ IsExposed ℝ P.carrier F ∧ Module.finrank ℝ (vectorSpan ℝ F) = k

def IsFacet (P : Polytope d) (F : Set (Vec d)) : Prop :=
  0 < d ∧ P.IsFaceDim (d - 1) F

def Facet (P : Polytope d) := {F : Set (Vec d) // P.IsFacet F}

def IsRidge (P : Polytope d) (F : Set (Vec d)) : Prop :=
  2 ≤ d ∧ P.IsFaceDim (d - 2) F

def vertexGraph (P : Polytope d) : SimpleGraph P.Vertex where
  Adj u v := u ≠ v ∧ ∃ E, P.IsFaceDim 1 E ∧ u.val ∈ E ∧ v.val ∈ E
  symm := by
    rintro u v ⟨hne, E, hE, hu, hv⟩
    exact ⟨hne.symm, E, hE, hv, hu⟩
  loopless := by intro u h; exact h.1 rfl

def facetGraph (P : Polytope d) : SimpleGraph P.Facet where
  Adj F G := F ≠ G ∧ P.IsRidge (F.val ∩ G.val)
  symm := by
    rintro F G ⟨hne, h⟩
    exact ⟨hne.symm, Set.inter_comm F.val G.val ▸ h⟩
  loopless := by intro F h; exact h.1 rfl

theorem carrier_isCompact (P : Polytope d) : IsCompact P.carrier :=
  P.generators.finite_toSet.isCompact_convexHull

theorem carrier_isBounded (P : Polytope d) : Bornology.IsBounded P.carrier :=
  P.carrier_isCompact.isBounded

theorem extremePoints_subset_generators (P : Polytope d) :
    P.carrier.extremePoints ℝ ⊆ (P.generators : Set (Vec d)) :=
  extremePoints_convexHull_subset

theorem finite_extremePoints (P : Polytope d) : (P.carrier.extremePoints ℝ).Finite :=
  P.generators.finite_toSet.subset P.extremePoints_subset_generators

def insertGenerator (P : Polytope d) (x : Vec d) : Polytope d := by
  classical
  exact ⟨insert x P.generators⟩

theorem carrier_insertGenerator (P : Polytope d) {x : Vec d} (hx : x ∈ P.carrier) :
    (P.insertGenerator x).carrier = P.carrier := by
  classical
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro y hy
    simp only [insertGenerator, Finset.mem_coe, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact subset_convexHull ℝ _ hy
  · apply convexHull_mono
    intro y hy
    simp only [insertGenerator, Finset.mem_coe, Finset.mem_insert]
    exact Or.inr hy

theorem isFacet_congr {P Q : Polytope d} (h : P.carrier = Q.carrier)
    (F : Set (Vec d)) : P.IsFacet F ↔ Q.IsFacet F := by
  simp only [IsFacet, IsFaceDim, h]

end Polytope

/-- A genuine full-dimensional hull with two marked parallel supporting facets. -/
structure Prismatoid (d : ℕ) where
  polytope : Polytope d
  fullDimensional : polytope.FullDimensional
  lower : polytope.Facet
  upper : polytope.Facet
  distinct : lower ≠ upper
  parallel : ∃ a : Vec d, a ≠ 0 ∧ ∃ l h : ℝ, l < h ∧
    (∀ x ∈ polytope.carrier, l ≤ dot a x ∧ dot a x ≤ h) ∧
    lower.val = polytope.carrier ∩ {x | dot a x = l} ∧
    upper.val = polytope.carrier ∩ {x | dot a x = h}
  covers : ∀ v : polytope.Vertex, v.val ∈ lower.val ∪ upper.val

def Prismatoid.WidthAtLeast {d : ℕ} (Q : Prismatoid d) (L : ℕ) : Prop :=
  Q.polytope.facetGraph.Reachable Q.lower Q.upper ∧
  ∀ w : Q.polytope.facetGraph.Walk Q.lower Q.upper, L ≤ w.length

def Prismatoid.WidthExactly {d : ℕ} (Q : Prismatoid d) (L : ℕ) : Prop :=
  (∃ w : Q.polytope.facetGraph.Walk Q.lower Q.upper, w.length = L) ∧
  ∀ w : Q.polytope.facetGraph.Walk Q.lower Q.upper, L ≤ w.length

end Hirsch13
