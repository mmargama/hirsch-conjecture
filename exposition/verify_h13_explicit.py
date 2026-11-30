#!/usr/bin/env python3
"""Standalone exact verifier (Python standard library only).

Input: h13_explicit.json with 26 integer points in R^13, two 13-subsets
(the bases) and a list of 13-subsets (claimed facets).

Checks, in exact integer arithmetic:
  1. every listed set spans a hyperplane (unique up to scale) with the other
     13 points strictly on one side: it is a simplex facet of the convex hull;
  2. every ridge of a listed facet lies in exactly two listed facets, so the
     list is closed under adjacency; the facet graph of a polytope is
     connected, hence the list is the complete facet list and the polytope is
     simplicial;
  3. every point lies in a listed facet (26 vertices); the two bases are
     listed facets, disjoint, 13 vertices each;
  4. the distance between the bases in the facet-ridge graph (BFS).
With --diameter it also computes the diameter of the facet-ridge graph,
i.e. the diameter of the polar simple 13-polytope with 26 facets.
"""
import json, sys
from collections import deque, defaultdict


def hyperplane(rows):
    """rows: 13 integer vectors of length 14 (homogeneous points). Returns the
    integer kernel vector of the 13 x 14 matrix (fraction-free elimination),
    or None if the rank is below 13."""
    m = [list(r) for r in rows]
    nr, nc = len(m), len(m[0])
    piv_cols = []
    prev = 1
    r = 0
    for c in range(nc):
        p = next((i for i in range(r, nr) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        for i in range(r + 1, nr):
            for j in range(c + 1, nc):
                m[i][j] = (m[i][j] * m[r][c] - m[i][c] * m[r][j]) // prev
            m[i][c] = 0
        prev = m[r][c]
        piv_cols.append(c)
        r += 1
        if r == nr:
            break
    if r < nr:
        return None
    free = [c for c in range(nc) if c not in piv_cols]
    assert len(free) == 1
    f = free[0]
    # back substitution over the rationals, cleared to integers at the end
    from fractions import Fraction
    x = [Fraction(0)] * nc
    x[f] = Fraction(1)
    for i in range(nr - 1, -1, -1):
        c = piv_cols[i]
        s = sum(Fraction(m[i][j]) * x[j] for j in range(c + 1, nc))
        x[c] = -s / m[i][c]
    den = 1
    from math import gcd
    for v in x:
        den = den * v.denominator // gcd(den, v.denominator)
    return [int(v * den) for v in x]


def main():
    path = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith('--') else 'h13_explicit.json'
    d = json.load(open(path))
    P = [list(map(int, p)) + [1] for p in d['vertices']]
    n = len(P)
    D = len(P[0]) - 1
    facets = [tuple(sorted(f)) for f in d['facets']]
    assert n == 26 and D == 13 and len(set(facets)) == len(facets)
    fs = set(facets)
    for F in facets:
        assert len(F) == D
        h = hyperplane([P[i] for i in F])
        assert h is not None, 'facet not affinely independent'
        signs = set()
        for i in range(n):
            if i in F:
                continue
            v = sum(a * b for a, b in zip(h, P[i]))
            assert v != 0, 'point on facet hyperplane'
            signs.add(v > 0)
        assert len(signs) == 1, 'not a supporting hyperplane'
    print('1. all', len(facets), 'listed sets are simplex facets')
    ridges = defaultdict(list)
    for k, F in enumerate(facets):
        for v in F:
            ridges[tuple(x for x in F if x != v)].append(k)
    assert all(len(v) == 2 for v in ridges.values())
    print('2. every ridge lies in exactly two listed facets: the list is complete,', len(ridges), 'ridges')
    top, bot = tuple(sorted(d['base_top'])), tuple(sorted(d['base_bottom']))
    assert set().union(*facets) == set(range(n))
    assert top in fs and bot in fs and not set(top) & set(bot) and len(top) == len(bot) == D
    print('3. 26 vertices; both bases are facets, disjoint, 13 vertices each')
    adj = [[] for _ in facets]
    for a, b in ridges.values():
        adj[a].append(b); adj[b].append(a)
    idx = {F: k for k, F in enumerate(facets)}

    def bfs(s):
        dist = [-1] * len(facets); dist[s] = 0; q = deque([s])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if dist[y] < 0:
                    dist[y] = dist[x] + 1; q.append(y)
        return dist
    dist = bfs(idx[bot])
    assert min(dist) >= 0
    print('4. distance between the bases:', dist[idx[top]], '(Hirsch bound for the polar: 26 - 13 = 13)')
    assert dist[idx[top]] == d['claimed_distance']
    if '--diameter' in sys.argv:
        diam = max(max(bfs(s)) for s in range(len(facets)))
        print('5. diameter of the facet-ridge graph:', diam)
    print('VERIFIED')


if __name__ == '__main__':
    main()
