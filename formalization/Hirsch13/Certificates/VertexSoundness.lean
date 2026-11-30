import Hirsch13.Certificates.Exposers
import Hirsch13.Certificates.Soundness

noncomputable section
namespace Hirsch13.Certificates
open Geometry

theorem exposer_sound (V : Vertices) (e : IntVec) (i : Fin 18)
    (h : ValidExposer V e i) : castPoint (V i) ∈ (hullOf V).carrier.extremePoints ℝ := by
  classical
  let f : Vec 5 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotLinear (castPoint e))
  apply strict_exposer_extreme ((hullOf V).generators : Set (Vec 5)) f (castPoint (V i))
  · simp [hullOf]
  · intro x hx hne
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have hji : j ≠ i := by
      intro he
      apply hne
      exact congrArg (fun k => castPoint (V k)) he
    change dot (castPoint e) (castPoint (V j)) < dot (castPoint e) (castPoint (V i))
    rw [cast_intDot, cast_intDot]
    exact_mod_cast h j hji

theorem exposed_input_injective (V : Vertices) (E : Fin 18 → IntVec)
    (h : ∀ i, ValidExposer V (E i) i) :
    Function.Injective (fun i => castPoint (V i)) := by
  intro i j he
  change castPoint (V i) = castPoint (V j) at he
  by_contra hne
  have hs := h i j (Ne.symm hne)
  have hc : dot (castPoint (E i)) (castPoint (V j)) <
      dot (castPoint (E i)) (castPoint (V i)) := by
    rw [cast_intDot, cast_intDot]
    exact_mod_cast hs
  rw [he] at hc
  exact (lt_irrefl _ hc)

def vertexOfExposer (V : Vertices) (E : Fin 18 → IntVec)
    (h : ∀ i, ValidExposer V (E i) i) (i : Fin 18) : (hullOf V).Vertex :=
  ⟨castPoint (V i), exposer_sound V (E i) i (h i)⟩

theorem vertexOfExposer_bijective (V : Vertices) (E : Fin 18 → IntVec)
    (h : ∀ i, ValidExposer V (E i) i) : Function.Bijective (vertexOfExposer V E h) := by
  classical
  constructor
  · intro i j he
    exact exposed_input_injective V E h (congrArg Subtype.val he)
  · intro v
    have hv := (hullOf V).extremePoints_subset_generators v.property
    rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
    exact ⟨i, Subtype.ext hi⟩

def vertexEquivOfExposers (V : Vertices) (E : Fin 18 → IntVec)
    (h : ∀ i, ValidExposer V (E i) i) : Fin 18 ≃ (hullOf V).Vertex :=
  Equiv.ofBijective (vertexOfExposer V E h) (vertexOfExposer_bijective V E h)

end Hirsch13.Certificates
