# A Hirsch counterexample in dimension 13

This Lean project proves the existence of a bounded full-dimensional real polytope with exactly 26 geometric facets and ordinary edge-graph diameter at least 14. The Hirsch allowance is 26 − 13 = 13.

## Verify

Use Lean 4.24.0 with Lake, Git, Bash and Python 3.9 or later. The first run requires network access for the pinned dependencies and their upstream cache. Run from this folder.

```sh
lake exe cache get
bash check.sh
```

The runner checks the local Lean modules in bounded batches, then builds both default targets and replays the audit. Success requires exit status zero, a transitive axiom whitelist pass, and the final module count. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. After a successful build the audit alone can be repeated with `lake env lean -j1 -DElab.async=false Audit.lean`.

## Theorems

All names below are in the `Hirsch13` namespace.

| Declaration | Statement |
| --- | --- |
| `seed_prismatoid_width_six` | The integer-coordinate five-dimensional hull has 18 actual vertices, nine on each of its parallel bases, and width exactly six. |
| `geometricFacetEquiv` | The 164 catalogue indices are in bijection with all geometric facets of the seed. |
| `Lift.exists_prismatoid13_width14` | Eight geometric lifts give a full-dimensional real 13-prismatoid with 26 vertices and width at least 14. |
| `exists_hirsch13_counterexample_with_diameter` | The ordinary polar has 26 facets, a connected vertex graph, diameter at least 14, and two reachable vertices between which every edge walk has length at least 14. |
| `exists_hirsch13_hirsch_violation` | The ordinary edge diameter strictly exceeds the number of facets minus 13. |

The [seed proof](Hirsch13/Seed.lean) recognises geometric facets by exhaustive exact certificates and proves the base distance using integer labels and a six-edge walk. The [final proof](Hirsch13/Counterexample.lean) transports width through the [lift](Hirsch13/Lift/Iteration.lean) and ordinary polarity.

## Provenance

The primary seed comes from the project's `hirsch13-witness/vertices.txt`, SHA-256 `363b678e4ac7e05d327e29c595e6917f982eb56c6efb568a259d3072d9223604`. Facet indices follow its `certificate.json`. Facet 0 is the upper base and facet 163 the lower base. The integer coordinates, exposing functionals, supporting hyperplanes, five-subset witnesses and graph labels are included as Lean source.

The general polytope geometry, lifting, polarity and certificate proof methods were adapted from the supplied dimension-17 project, `counterexample_lean.zip`, SHA-256 `1223c35371ad1de0f75d0b86ac351fc5279f8de24298966d36883989db6f2f26`. The mathematical lifting argument is Santos's Strong d-step Theorem for prismatoids. Its one-step construction and the polarity argument are proved in the distributed sources. [Santos, Theorem 2.6](https://annals.math.princeton.edu/wp-content/uploads/annals-v176-n1-p07-p.pdf#page=10)

The toolchain and manifest pin Lean 4.24.0 and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The verification uses this folder and the pinned upstream dependencies.
