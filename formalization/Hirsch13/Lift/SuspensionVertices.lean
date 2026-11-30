import Hirsch13.Lift.Suspension
import Hirsch13.Geometry.VertexExposers

noncomputable section

namespace Hirsch13.Lift

theorem upper_vertex {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    point v.val 1 ∈ (suspension P v).carrier.extremePoints ℝ := by
  apply Geometry.strict_exposer_extreme ((suspension P v).generators : Set (Vec (d + 1)))
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).toContinuousLinearMap
  · exact (mem_suspension_generators P v _).mpr (Or.inl rfl)
  · intro x hx hne
    rcases (mem_suspension_generators P v x).mp hx with rfl | rfl | ⟨y, hy, rfl⟩
    · exact (hne rfl).elim
    · norm_num [point]
    · norm_num [point, embed, Matrix.vecHead]

theorem lower_vertex {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    point v.val (-1) ∈ (suspension P v).carrier.extremePoints ℝ := by
  apply Geometry.strict_exposer_extreme ((suspension P v).generators : Set (Vec (d + 1)))
    (-(LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0)).toContinuousLinearMap
  · exact (mem_suspension_generators P v _).mpr (Or.inr (Or.inl rfl))
  · intro x hx hne
    rcases (mem_suspension_generators P v x).mp hx with rfl | rfl | ⟨y, hy, rfl⟩
    · norm_num [point]
    · exact (hne rfl).elim
    · norm_num [point, embed, Matrix.vecHead]

theorem retained_vertex {d : ℕ} (P : Polytope d) (v w : P.Vertex) (hw : w ≠ v) :
    embed w.val ∈ (suspension P v).carrier.extremePoints ℝ := by
  obtain ⟨f, hf⟩ := Geometry.vertex_has_strict_exposer P w
  have hvw : v.val ≠ w.val := by
    intro he
    exact hw (Subtype.ext he.symm)
  apply Geometry.strict_exposer_extreme ((suspension P v).generators : Set (Vec (d + 1)))
    (f.comp project.toContinuousLinearMap)
  · exact (mem_suspension_generators P v _).mpr
      (Or.inr (Or.inr ⟨w.val, P.extremePoints_subset_generators w.property, rfl⟩))
  · intro x hx hne
    rcases (mem_suspension_generators P v x).mp hx with rfl | rfl | ⟨y, hy, rfl⟩
    · simpa using hf v.val (P.extremePoints_subset_generators v.property) hvw
    · simpa using hf v.val (P.extremePoints_subset_generators v.property) hvw
    · have hyw : y ≠ w.val := fun he => hne (congrArg embed he)
      simpa using hf y hy hyw

theorem chosen_vertex_not_extreme {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    embed v.val ∉ (suspension P v).carrier.extremePoints ℝ := by
  intro he
  have hseg : embed v.val ∈ openSegment ℝ (point v.val 1) (point v.val (-1)) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num [point, embed, Matrix.vecHead, Matrix.vecTail]
    · simp [point, embed, Matrix.vecHead, Matrix.vecTail]
      ring
  have hh := he.2 (upper_mem_suspension P v) (lower_mem_suspension P v) hseg
  have h0 := congrFun hh 0
  norm_num [point, embed, Matrix.vecHead] at h0

theorem original_vertex_of_embedded_extreme {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (x : Vec d) (hx : x ∈ P.carrier)
    (he : embed x ∈ (suspension P v).carrier.extremePoints ℝ) :
    x ∈ P.carrier.extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  intro a ha b hb hseg
  have hseg' : embed x ∈ openSegment ℝ (embed a) (embed b) := by
    obtain ⟨r, s, hr, hs, hrs, heq⟩ := hseg
    refine ⟨r, s, hr, hs, hrs, ?_⟩
    simpa only [map_add, map_smul] using congrArg embed heq
  exact embed_injective (he.2 (embed_mem_suspension P v ha) (embed_mem_suspension P v hb) hseg')

/-- Exact extreme-point description, independent of full dimensionality and
without assuming that the old generator list is irredundant. -/
theorem suspension_extremePoints {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    (suspension P v).carrier.extremePoints ℝ =
      {point v.val 1, point v.val (-1)} ∪
        embed '' (P.carrier.extremePoints ℝ \ {v.val}) := by
  ext z
  constructor
  · intro hz
    have hgen := (suspension P v).extremePoints_subset_generators hz
    rcases (mem_suspension_generators P v z).mp hgen with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl (Set.mem_insert _ _)
    · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · have hxv : x ≠ v.val := by
        intro he
        exact chosen_vertex_not_extreme P v (he ▸ hz)
      exact Or.inr ⟨x, ⟨original_vertex_of_embedded_extreme P v x
        (subset_convexHull ℝ _ hx) hz, hxv⟩, rfl⟩
  · rintro (hz | ⟨x, ⟨hx, hxv⟩, rfl⟩)
    · rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact upper_vertex P v
      · have he := Set.mem_singleton_iff.mp hz
        rw [he]
        exact lower_vertex P v
    · exact retained_vertex P v ⟨x, hx⟩ (fun he => hxv (congrArg Subtype.val he))

end Hirsch13.Lift

namespace Hirsch13.Lift

/-- The two apex indices and the surviving old vertices exhaust the actual
vertices of the suspension. -/
def suspensionVertexAt {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    {w : P.Vertex // w ≠ v} ⊕ Bool → (suspension P v).Vertex
  | Sum.inl w => ⟨embed w.val.val, retained_vertex P v w.val w.property⟩
  | Sum.inr false => ⟨point v.val (-1), lower_vertex P v⟩
  | Sum.inr true => ⟨point v.val 1, upper_vertex P v⟩

theorem suspensionVertexAt_injective {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    Function.Injective (suspensionVertexAt P v) := by
  intro a b he
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      exact embed_injective (congrArg Subtype.val he)
    | inr b =>
      have hh := congrFun (congrArg Subtype.val he) 0
      cases b <;> norm_num [suspensionVertexAt, point, embed, Matrix.vecHead] at hh
  | inr a =>
    cases b with
    | inl b =>
      have hh := congrFun (congrArg Subtype.val he) 0
      cases a <;> norm_num [suspensionVertexAt, point, embed, Matrix.vecHead] at hh
    | inr b =>
      have hh := congrFun (congrArg Subtype.val he) 0
      cases a <;> cases b <;> first | rfl | norm_num [suspensionVertexAt, point] at hh

theorem suspensionVertexAt_surjective {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    Function.Surjective (suspensionVertexAt P v) := by
  intro z
  have hz := (Set.ext_iff.mp (suspension_extremePoints P v) z.val).mp z.property
  rcases hz with hz | ⟨x, ⟨hx, hxv⟩, heq⟩
  · rcases Set.mem_insert_iff.mp hz with he | he
    · exact ⟨Sum.inr true, Subtype.ext he.symm⟩
    · exact ⟨Sum.inr false, Subtype.ext (Set.mem_singleton_iff.mp he).symm⟩
  · let w : P.Vertex := ⟨x, hx⟩
    have hw : w ≠ v := fun he => hxv (congrArg Subtype.val he)
    exact ⟨Sum.inl ⟨w, hw⟩, Subtype.ext heq⟩

def suspensionVertexEquiv {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    {w : P.Vertex // w ≠ v} ⊕ Bool ≃ (suspension P v).Vertex :=
  Equiv.ofBijective (suspensionVertexAt P v)
    ⟨suspensionVertexAt_injective P v, suspensionVertexAt_surjective P v⟩

theorem suspension_vertex_count {d : ℕ} (P : Polytope d) (v : P.Vertex) :
    Nat.card (suspension P v).Vertex = Nat.card P.Vertex + 1 := by
  classical
  letI : Fintype P.Vertex := P.finite_extremePoints.fintype
  letI : Fintype (suspension P v).Vertex := (suspension P v).finite_extremePoints.fintype
  have hc := Fintype.card_congr (suspensionVertexEquiv P v)
  simp only [Fintype.card_sum, Fintype.card_bool] at hc
  have hcomp : Fintype.card {w : P.Vertex // w ≠ v} = Fintype.card P.Vertex - 1 := by
    simpa using Fintype.card_subtype_compl (fun w : P.Vertex => w = v)
  have hpos : 0 < Fintype.card P.Vertex := Fintype.card_pos_iff.mpr ⟨v⟩
  simp only [Nat.card_eq_fintype_card]
  omega

end Hirsch13.Lift
