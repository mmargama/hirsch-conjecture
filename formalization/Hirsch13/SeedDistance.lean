import Hirsch13.SeedFacetGraph
import Hirsch13.Data.WidthChecks
import Hirsch13.Graph.Labels

noncomputable section
namespace Hirsch13
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The report's six edges checked in the proved geometric catalogue graph. -/
def catalogueBaseWalk : catalogueGraph.Walk Data.negativeBase Data.positiveBase :=
  .cons (by decide : catalogueGraph.Adj Data.negativeBase 62)
    (.cons (by decide : catalogueGraph.Adj 62 17)
      (.cons (by decide : catalogueGraph.Adj 17 5)
        (.cons (by decide : catalogueGraph.Adj 5 6)
          (.cons (by decide : catalogueGraph.Adj 6 1)
            (.cons (by decide : catalogueGraph.Adj 1 Data.positiveBase) .nil)))))

def seedBaseWalk : seed.facetGraph.Walk seedLowerBase seedUpperBase :=
  catalogueBaseWalk.map catalogueGraphIso.toHom

theorem seedBaseWalk_length : seedBaseWalk.length = 6 := by
  change (catalogueBaseWalk.map _).length = 6
  rw [SimpleGraph.Walk.length_map]
  rfl

theorem seed_bases_reachable : seed.facetGraph.Reachable seedLowerBase seedUpperBase :=
  seedBaseWalk.reachable


theorem labels_step_on_catalogue_edges (i j : Fin 164) (h : catalogueGraph.Adj i j) :
    Data.labels j ≤ Data.labels i + 1 :=
  (Data.width_rows i j).resolve_right (fun hn => hn h.2)

theorem catalogue_walk_lower {i j : Fin 164} (w : catalogueGraph.Walk i j) :
    Data.labels j ≤ Data.labels i + w.length :=
  Graph.label_le_add_length catalogueGraph Data.labels
    (fun h => labels_step_on_catalogue_edges _ _ h) w

theorem seed_base_walk_lower (w : seed.facetGraph.Walk seedLowerBase seedUpperBase) :
    6 ≤ w.length := by
  have h := catalogue_walk_lower (w.reverse.map catalogueGraphIso.symm.toHom)
  have hn : catalogueGraphIso.symm seedLowerBase = Data.negativeBase :=
    catalogueGraphIso.symm_apply_apply Data.negativeBase
  have hp : catalogueGraphIso.symm seedUpperBase = Data.positiveBase :=
    catalogueGraphIso.symm_apply_apply Data.positiveBase
  change Data.labels (catalogueGraphIso.symm seedLowerBase) ≤
    Data.labels (catalogueGraphIso.symm seedUpperBase) +
      (w.reverse.map catalogueGraphIso.symm.toHom).length at h
  simpa only [hn, hp, Data.negative_base_label, Data.positive_base_label,
    Nat.zero_add, SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_reverse] using h

theorem seed_width_exactly_six : seedPrismatoid.WidthExactly 6 :=
  ⟨⟨seedBaseWalk, seedBaseWalk_length⟩, seed_base_walk_lower⟩

end Hirsch13
