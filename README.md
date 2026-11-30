# A counterexample to the Hirsch conjecture in dimension 13

[Read the exposition (PDF)](exposition/manuscript.pdf) · [LaTeX source](exposition/manuscript.tex) · [Lean formalisation](formalization/README.md)

The bounded Hirsch conjecture asserted that any two vertices of a bounded convex polytope of dimension $d$ with $n$ facets can be joined by a path of at most $n-d$ edges.

The explicit simple polytope described here has dimension **13**, **26 facets** and **3,260 vertices**. Its edge diameter is **14**, one more than the Hirsch bound of $26-13=13$. The exposition lists the 18 vertices of the five-dimensional seed. The [coordinate certificate](exposition/h13_explicit.json) gives the 26 vertices of the 13-dimensional dual polytope and its facet list.

## Verify the Lean proof

Lean proves that there exists a bounded, full-dimensional real polytope of dimension 13 with exactly 26 facets and two vertices at edge distance at least 14. The proof checks the width-six seed, the eight lifting steps and polarity. The final theorem is [`Hirsch13.exists_hirsch13_counterexample_with_diameter`](formalization/Hirsch13/Counterexample.lean).

With [elan](https://github.com/leanprover/elan), Git, Bash and Python 3.9 or later installed, run from the repository root:

```sh
cd formalization
lake exe cache get
bash check.sh
```

The project pins Lean 4.24.0 and its dependencies. The first build needs access to the upstream packages and cache. The last two lines of a successful run are:

```text
PASS: transitive axiom whitelist for 3502 Hirsch13 theorems
PASS: 199 proof and audit modules checked.
```

See the [formalisation guide](formalization/README.md) for the theorem statements and axiom audit.

## Verify the explicit coordinates

The separate coordinate certificate establishes simplicity, the count of 3,260 vertices and the exact diameter of 14 for the example in the exposition. From the repository root, run with Python 3 and assertions enabled (the default).

```sh
python3 exposition/verify_h13_explicit.py exposition/h13_explicit.json --diameter
```

The checker validates the supporting hyperplanes and ridge incidences, then computes graph distances. Its output gives 3,260 simplex facets of the dual, 21,190 ridges, distance 14 between the two designated facets and diameter 14 over all facet pairs.

## Build the exposition

From the repository root, run `cd exposition` followed by `latexmk -pdf manuscript.tex`.
