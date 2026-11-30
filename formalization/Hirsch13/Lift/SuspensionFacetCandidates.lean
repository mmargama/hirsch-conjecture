import Hirsch13.Lift.SuspensionDimension
import Hirsch13.Geometry.FacetExtension

noncomputable section
namespace Hirsch13.Lift

theorem project_mem_original {d : ℕ} (P : Polytope d) (v : P.Vertex)
    {y : Vec (d + 1)} (hy : y ∈ (suspension P v).carrier) : project y ∈ P.carrier := by
  have hsub : project '' (suspension P v).carrier ⊆ P.carrier := by
    rw [Polytope.carrier, project.image_convexHull]
    apply convexHull_min _ (convex_convexHull ℝ (P.generators : Set (Vec d)))
    rintro _ ⟨z, hz, rfl⟩
    rcases (mem_suspension_generators P v z).mp hz with rfl | rfl | ⟨x, hx, rfl⟩
    · simpa using v.property.1
    · simpa using v.property.1
    · simpa using (subset_convexHull ℝ (P.generators : Set (Vec d)) hx)
  exact hsub ⟨y, hy, rfl⟩

def facetNormal {d : ℕ} (v : Vec d) (f : Vec d →ₗ[ℝ] ℝ) (c s : ℝ) :
    Vec (d + 1) →ₗ[ℝ] ℝ :=
  f.comp project + (s * (c - f v)) • LinearMap.proj 0

@[simp] theorem facetNormal_embed {d : ℕ} (v : Vec d) (f : Vec d →ₗ[ℝ] ℝ)
    (c s : ℝ) (x : Vec d) : facetNormal v f c s (embed x) = f x := by
  simp [facetNormal]

@[simp] theorem facetNormal_point {d : ℕ} (v : Vec d) (f : Vec d →ₗ[ℝ] ℝ)
    (c s h : ℝ) (x : Vec d) : facetNormal v f c s (point x h) = f x + s * (c - f v) * h := by
  simp [facetNormal]

theorem facetNormal_ne_zero {d : ℕ} (v : Vec d) (f : Vec d →ₗ[ℝ] ℝ)
    (hf : f ≠ 0) (c s : ℝ) : facetNormal v f c s ≠ 0 := by
  intro he
  apply hf
  apply LinearMap.ext
  intro x
  have hh := congrArg (fun g : Vec (d + 1) →ₗ[ℝ] ℝ => g (embed x)) he
  simpa using hh

/-- An explicit supporting functional builds a genuine suspension facet.
The two signs coincide when the chosen old vertex lies in the old facet. -/
theorem supportFace_isFacet {d : ℕ} (P : Polytope d) (v : P.Vertex) (F : P.Facet)
    (f : Vec d →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ)
    (hbound : ∀ x ∈ P.carrier, f x ≤ c) (heq : F.val = P.carrier ∩ {x | f x = c})
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (suspension P v).IsFacet ((suspension P v).carrier ∩ {y | facetNormal v.val f c s y = c}) := by
  let g := facetNormal v.val f c s
  let H := (suspension P v).carrier ∩ {y | g y = c}
  have hv : f v.val ≤ c := hbound v.val v.property.1
  have hgen : ∀ y ∈ (suspension P v).generators, g y ≤ c := by
    intro y hy
    rcases (mem_suspension_generators P v y).mp hy with rfl | rfl | ⟨x, hx, rfl⟩
    · rcases hs with rfl | rfl <;> simp only [g, facetNormal_point] <;> linarith
    · rcases hs with rfl | rfl <;> simp only [g, facetNormal_point] <;> linarith
    · simpa [g] using hbound x (subset_convexHull ℝ _ hx)
  have hHex : IsExposed ℝ (suspension P v).carrier H :=
    Geometry.support_isExposed ((suspension P v).generators : Set (Vec (d + 1)))
      g.toContinuousLinearMap c hgen
  have hapex : point v.val s ∈ H := by
    constructor
    · rcases hs with rfl | rfl
      · exact upper_mem_suspension P v
      · exact lower_mem_suspension P v
    · rcases hs with rfl | rfl <;> simp [g] <;> ring
  have hbase : embed '' F.val ⊆ H := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨embed_mem_suspension P v (F.property.2.2.1.subset hx),
      by simpa [g] using ((heq ▸ hx).2 : f x = c)⟩
  have hlow := Submodule.finrank_mono (vectorSpan_mono ℝ
    (Set.insert_subset hapex hbase : insert (point v.val s) (embed '' F.val) ⊆ H))
  have hsne : point v.val s 0 ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [pyramid_vectorSpan_rank F.val F.property.2.1 _ hsne, F.property.2.2.2] at hlow
  have hker := Geometry.support_vectorSpan_le_ker H ⟨_, hapex⟩ g c (fun _ hy => hy.2)
  have hu := Submodule.finrank_mono hker
  have hg : g ≠ 0 := facetNormal_ne_zero v.val f hf c s
  rw [(Geometry.nonzero_functional_kernel_rank g hg).2] at hu
  have hd := F.property.1
  refine ⟨by omega, ⟨_, hapex⟩, hHex, ?_⟩
  change Module.finrank ℝ (vectorSpan ℝ H) = (d + 1) - 1
  omega

theorem supportFace_section {d : ℕ} (P : Polytope d) (v : P.Vertex) (F : P.Facet)
    (f : Vec d →ₗ[ℝ] ℝ) (c s : ℝ)
    (heq : F.val = P.carrier ∩ {x | f x = c}) (x : Vec d) :
    embed x ∈ (suspension P v).carrier ∩ {y | facetNormal v.val f c s y = c} ↔ x ∈ F.val := by
  constructor
  · rintro ⟨hx, hf⟩
    rw [heq]
    exact ⟨by simpa using project_mem_original P v hx, by simpa using hf⟩
  · intro hx
    exact ⟨embed_mem_suspension P v (F.property.2.2.1.subset hx),
      by simpa using ((heq ▸ hx).2 : f x = c)⟩

/-- Every old facet has a genuine new facet over each chosen apex, with the
exact old facet as its height-zero section. -/
theorem exists_suspension_facet {d : ℕ} (P : Polytope d) (hP : P.FullDimensional)
    (v : P.Vertex) (F : P.Facet) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ G : (suspension P v).Facet,
      (∀ x : Vec d, embed x ∈ G.val ↔ x ∈ F.val) ∧ point v.val s ∈ G.val := by
  obtain ⟨f, hf, c, hbound, heq⟩ := Geometry.facet_support_nonzero P hP F
  refine ⟨⟨_, supportFace_isFacet P v F f hf c hbound heq s hs⟩,
    supportFace_section P v F f c s heq, ?_⟩
  constructor
  · rcases hs with rfl | rfl
    · exact upper_mem_suspension P v
    · exact lower_mem_suspension P v
  · rcases hs with rfl | rfl <;> simp

/-- A full-dimensional pyramid shared by two actual facets forces equality.
This does not assume that its base is a simplex. -/
theorem suspension_facets_eq_of_common_pyramid {d : ℕ} (P : Polytope d) (v : P.Vertex)
    (F : P.Facet) (s : ℝ) (hs : s ≠ 0) (G H : (suspension P v).Facet)
    (hGF : embed '' F.val ⊆ G.val) (hHF : embed '' F.val ⊆ H.val)
    (hGp : point v.val s ∈ G.val) (hHp : point v.val s ∈ H.val) : G = H := by
  let R := G.val ∩ H.val
  have hRne : R.Nonempty := ⟨_, hGp, hHp⟩
  have hRex : IsExposed ℝ (suspension P v).carrier R :=
    G.property.2.2.1.inter H.property.2.2.1
  have hsub : insert (point v.val s) (embed '' F.val) ⊆ R := by
    apply Set.insert_subset (show point v.val s ∈ R from ⟨hGp, hHp⟩)
    intro x hx
    exact ⟨hGF hx, hHF hx⟩
  have hlo := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  rw [pyramid_vectorSpan_rank F.val F.property.2.1 _ (by simpa using hs),
    F.property.2.2.2] at hlo
  have hhi := Submodule.finrank_mono
    (vectorSpan_mono ℝ (Set.inter_subset_left : R ⊆ G.val))
  rw [G.property.2.2.2] at hhi
  change Module.finrank ℝ (vectorSpan ℝ R) ≤ (d + 1) - 1 at hhi
  have hd := F.property.1
  have hrank : Module.finrank ℝ (vectorSpan ℝ R) = (d + 1) - 1 := by omega
  have he := Geometry.face_eq_of_subset_of_same_dim (suspension P v) R G.val
    ⟨hRne, hRex, hrank⟩ G.property.2 Set.inter_subset_left
  apply Geometry.facet_eq_of_subset (suspension P v) G H
  intro x hx
  exact ((he.symm ▸ hx) : x ∈ R).2

end Hirsch13.Lift
