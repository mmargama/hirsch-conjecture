import Hirsch13.Lift.Perturbation

noncomputable section
namespace Hirsch13.Lift

/-- A perturbation moves the finite stored generators; it does not presuppose
that all stored generators are vertices. -/
def perturbedPolytope {d : ℕ} (P : Polytope d)
    (q : ℝ → {x : Vec d // x ∈ P.generators} → Vec d) (t : ℝ) : Polytope d := by
  classical
  exact ⟨Finset.univ.image (q t)⟩

def generatorOfVertex {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    {x : Vec d // x ∈ P.generators} :=
  ⟨v.val, P.extremePoints_subset_generators v.property⟩

/-- Every old actual vertex remains exposed under sufficiently small
continuous perturbations of all stored generators, including redundant ones.
The exposing functionals are constructed from the old geometry. -/
theorem vertices_stable_under_perturbation {d : ℕ} (P : Polytope d)
    (q : ℝ → {x : Vec d // x ∈ P.generators} → Vec d)
    (hq : ∀ j, ContinuousAt (fun t => q t j) 0) (hq0 : ∀ j, q 0 j = j.val) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ v : P.Vertex,
      q t (generatorOfVertex P v) ∈ (perturbedPolytope P q t).carrier.extremePoints ℝ := by
  classical
  letI : Fintype P.Vertex := P.finite_extremePoints.fintype
  let f : P.Vertex → Vec d →L[ℝ] ℝ :=
    fun v => (Geometry.vertex_has_strict_exposer P v).choose
  let J := {p : P.Vertex × {x : Vec d // x ∈ P.generators} // p.2.val ≠ p.1.val}
  let gap : J → ℝ → ℝ := fun j t =>
    f j.val.1 (q t (generatorOfVertex P j.val.1)) - f j.val.1 (q t j.val.2)
  have hgap : ∀ j, ContinuousAt (gap j) 0 := by
    intro j
    exact ((f j.val.1).continuous.continuousAt.comp (hq (generatorOfVertex P j.val.1))).sub
      ((f j.val.1).continuous.continuousAt.comp (hq j.val.2))
  have hgap0 : ∀ j, 0 < gap j 0 := by
    intro j
    dsimp only [gap]
    rw [hq0, hq0]
    exact sub_pos.mpr ((Geometry.vertex_has_strict_exposer P j.val.1).choose_spec
      j.val.2.val j.val.2.property j.property)
  obtain ⟨ε, hε, hεgap⟩ := finite_strict_nonzero_radius gap (fun _ : Fin 0 => fun _ => (0 : ℝ))
    hgap (by intro j; exact Fin.elim0 j) hgap0 (by intro j; exact Fin.elim0 j)
  refine ⟨ε, hε, ?_⟩
  intro t ht v
  apply Geometry.strict_exposer_extreme
    ((perturbedPolytope P q t).generators : Set (Vec d)) (f v)
  · simp [perturbedPolytope]
  · intro x hx hne
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjv : j.val ≠ v.val := by
      intro he
      apply hne
      exact congrArg (q t) (Subtype.ext he)
    exact sub_pos.mp ((hεgap t ht).1 ⟨(v, j), hjv⟩)

end Hirsch13.Lift
