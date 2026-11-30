# A counterexample to the Hirsch conjecture in dimension 13

[Read the exposition (PDF)](exposition/manuscript.pdf) · [LaTeX source](exposition/manuscript.tex) · [Lean formalisation](formalization/README.md)

The bounded Hirsch conjecture asserted that any two vertices of a bounded convex polytope of dimension $d$ with $n$ facets can be joined by a path of at most $n-d$ edges.

The explicit simple polytope described here has dimension **13**, **26 facets** and **3,260 vertices**. Its edge diameter is **14**, one more than the Hirsch bound of $26-13=13$. The exposition gives integer coordinates for the dual polytope and explains how to recover its complete facet graph.

## Verify the result

The [accompanying Lean formalisation](formalization/README.md) is in preparation. Once the Lake project has been added, the intended build from the repository root, with [elan](https://github.com/leanprover/elan) and Git installed, is

```sh
cd formalization
lake build
```

This revision contains no Lean proof to build. The exact computational proof can already be checked from the repository root with Python 3 and its standard library. Run with assertions enabled (the Python default).

```sh
python3 exposition/verify_h13_explicit.py exposition/h13_explicit.json --diameter
```

The checker validates the supporting hyperplanes and ridge incidences, then computes graph distances. Its output gives 3,260 simplex facets of the dual, 21,190 ridges, distance 14 between the two designated facets and diameter 14 over all facet pairs.

## Build the exposition

From the repository root, run `cd exposition` followed by `latexmk -pdf manuscript.tex`.
