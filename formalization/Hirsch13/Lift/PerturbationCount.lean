import Hirsch13.Lift.PerturbationVertices

noncomputable section
namespace Hirsch13.Lift

theorem generators_injective_under_perturbation {d : ℕ} (P : Polytope d)
    (q : ℝ → {x : Vec d // x ∈ P.generators} → Vec d)
    (hq : ∀ j, ContinuousAt (fun t => q t j) 0) (hq0 : ∀ j, q 0 j = j.val) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → Function.Injective (q t) := by
  classical
  let I := {x : Vec d // x ∈ P.generators}
  let J := {p : I × I // p.1 ≠ p.2}
  let gap : J → ℝ → ℝ := fun j t => dist (q t j.val.1) (q t j.val.2)
  have hgap : ∀ j, ContinuousAt (gap j) 0 := fun j => (hq j.val.1).dist (hq j.val.2)
  have hgap0 : ∀ j, 0 < gap j 0 := by
    intro j
    dsimp only [gap]
    rw [hq0, hq0]
    exact dist_pos.mpr (fun he => j.property (Subtype.ext he))
  obtain ⟨ε, hε, hg⟩ := finite_strict_nonzero_radius gap (fun _ : Fin 0 => fun _ => (0 : ℝ))
    hgap (by intro j; exact Fin.elim0 j) hgap0 (by intro j; exact Fin.elim0 j)
  refine ⟨ε, hε, ?_⟩
  intro t ht i j he
  by_contra hne
  have hpos := (hg t ht).1 ⟨(i, j), hne⟩
  change 0 < dist (q t i) (q t j) at hpos
  rw [he, dist_self] at hpos
  exact lt_irrefl 0 hpos

/-- Exact count stability requires an irredundant old generator list.
For an arbitrary input polytope, apply this to its proved `vertexHull`. -/
theorem vertex_count_stable_under_perturbation {d : ℕ} (P : Polytope d)
    (hirr : ∀ x ∈ P.generators, x ∈ P.carrier.extremePoints ℝ)
    (q : ℝ → {x : Vec d // x ∈ P.generators} → Vec d)
    (hq : ∀ j, ContinuousAt (fun t => q t j) 0) (hq0 : ∀ j, q 0 j = j.val) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      Nat.card (perturbedPolytope P q t).Vertex = Nat.card P.Vertex := by
  classical
  obtain ⟨εi, hi, hinj⟩ := generators_injective_under_perturbation P q hq hq0
  obtain ⟨εv, hv, hverts⟩ := vertices_stable_under_perturbation P q hq hq0
  refine ⟨min εi εv, lt_min hi hv, ?_⟩
  intro t ht
  have hit := hinj t (ht.trans_le (min_le_left _ _))
  have hvt := hverts t (ht.trans_le (min_le_right _ _))
  let f : P.Vertex → (perturbedPolytope P q t).Vertex :=
    fun v => ⟨q t (generatorOfVertex P v), hvt v⟩
  have hf : Function.Bijective f := by
    constructor
    · intro v w he
      apply Subtype.ext
      exact congrArg (fun j : {x : Vec d // x ∈ P.generators} => j.val)
        (hit (congrArg Subtype.val he))
    · intro y
      have hy := (perturbedPolytope P q t).extremePoints_subset_generators y.property
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hy
      refine ⟨⟨j.val, hirr j.val j.property⟩, ?_⟩
      apply Subtype.ext
      exact he
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end Hirsch13.Lift
