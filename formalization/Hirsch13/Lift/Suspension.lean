import Hirsch13.Geometry.Definitions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic



noncomputable section
namespace Hirsch13.Lift

/-- The first coordinate is the new height. -/
def point {d : ℕ} (x : Vec d) (h : ℝ) : Vec (d + 1) := Fin.cons h x

def embed {d : ℕ} : Vec d →ₗ[ℝ] Vec (d + 1) :=
  (0 : Vec d →ₗ[ℝ] ℝ).vecCons LinearMap.id

def project {d : ℕ} : Vec (d + 1) →ₗ[ℝ] Vec d :=
  LinearMap.pi (fun i => LinearMap.proj i.succ)

@[simp] theorem embed_apply {d : ℕ} (x : Vec d) : embed x = point x 0 := rfl
@[simp] theorem point_zero {d : ℕ} (x : Vec d) (h : ℝ) : point x h 0 = h := by simp [point]
@[simp] theorem point_succ {d : ℕ} (x : Vec d) (h : ℝ) (i : Fin d) :
    point x h i.succ = x i := by simp [point]
@[simp] theorem project_point {d : ℕ} (x : Vec d) (h : ℝ) : project (point x h) = x := by
  ext i
  simp [project, point]
@[simp] theorem project_embed {d : ℕ} (x : Vec d) : project (embed x) = x := by simp

theorem embed_injective {d : ℕ} : Function.Injective (embed : Vec d → Vec (d + 1)) := by
  intro x y he
  have hh := congrArg project he
  simpa using hh

/-- The original chosen point is retained as a redundant generator. -/
def suspension {d : ℕ} (P : Polytope d) (v : P.Vertex) : Polytope (d + 1) := by
  classical
  exact ⟨insert (point v.val 1) (insert (point v.val (-1)) (P.generators.image embed))⟩

theorem mem_suspension_generators {d : ℕ} (P : Polytope d) (v : P.Vertex) (y : Vec (d + 1)) :
    y ∈ (suspension P v).generators ↔
      y = point v.val 1 ∨ y = point v.val (-1) ∨ ∃ x ∈ P.generators, embed x = y := by
  classical
  simp [suspension]

theorem upper_mem_suspension {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    point v.val 1 ∈ (suspension P v).carrier :=
  subset_convexHull ℝ _ ((mem_suspension_generators P v _).mpr (Or.inl rfl))

theorem lower_mem_suspension {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    point v.val (-1) ∈ (suspension P v).carrier :=
  subset_convexHull ℝ _ ((mem_suspension_generators P v _).mpr (Or.inr (Or.inl rfl)))

theorem embed_mem_suspension {d : ℕ} (P : Polytope d) (v : P.Vertex)
    {x : Vec d} (hx : x ∈ P.carrier) : embed x ∈ (suspension P v).carrier := by
  have hsub : embed '' (P.generators : Set (Vec d)) ⊆
      ((suspension P v).generators : Set (Vec (d + 1))) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_suspension_generators P v _).mpr (Or.inr (Or.inr ⟨x, hx, rfl⟩))
  apply convexHull_mono hsub
  rw [← embed.image_convexHull]
  exact ⟨x, hx, rfl⟩

/-- Full dimension comes from the embedded old affine span and a nonzero
new height direction. This includes the zero-dimensional starting case. -/
theorem suspension_fullDimensional {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (hP : P.FullDimensional) : (suspension P v).FullDimensional := by
  let A := affineSpan ℝ (suspension P v).carrier
  have hmap : (affineSpan ℝ P.carrier).map embed.toAffineMap ≤ A := by
    rw [AffineSubspace.map_span]
    apply affineSpan_mono
    rintro _ ⟨x, hx, rfl⟩
    exact embed_mem_suspension P v hx
  have hemb : ∀ x : Vec d, embed x ∈ A := by
    intro x
    apply hmap
    rw [hP]
    exact AffineSubspace.mem_map.mpr ⟨x, by simp, rfl⟩
  have hup : point v.val 1 ∈ A := mem_affineSpan ℝ (upper_mem_suspension P v)
  have hdir := AffineSubspace.vsub_mem_direction hup (hemb v.val)
  apply top_unique
  intro y _
  have hh := AffineSubspace.vadd_mem_of_mem_direction
    (A.direction.smul_mem (y 0) hdir) (hemb (project y))
  convert hh using 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [point, embed, project, Matrix.vecHead, Matrix.vecTail]
  · simp [point, embed, project, Matrix.vecHead, Matrix.vecTail]

end Hirsch13.Lift
