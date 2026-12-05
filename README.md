# Semi-hyperbolic color codes

A page for looking up the parameters [[n, k, d]] of the semi-hyperbolic color
codes of [arXiv:2610.03682](https://arxiv.org/abs/2610.03682) (Higgott et al.,
"Low-Overhead Quantum Error Correction with Boundary-Connected Planar
Modules").

**Live page:** https://stavan-jain.github.io/hyperbolic-color-codes/

A code is specified by three things:

- a triangle group type (r, s, t), giving the 2r.2s.2t tiling;
- a torsion-free normal subgroup Γ of the triangle group with finite quotient
  G, chosen from a catalog (one row per tiling, listed by |G|);
- a side length L: every triangle of the tiling is cut into L² smaller ones.

The page shows [[n, k, d]] and draws the code in the hyperbolic disk. Faces are
checks and vertices are qubits. "One copy of the surface" brightens a patch
containing every triangle of the closed surface exactly once; boundary sides
with the same letter are glued together. The white dots are a logical operator
of weight d.

## How the distance is found

Everything is computed in the browser by `engine.js`, in a web worker:

1. Two bounds are computed from shortest homologically nontrivial cycles: a
   lower bound from the restricted lattices and an upper bound from the shrunk
   lattices.
2. If they agree, that is the distance.
3. Otherwise an exact search enumerates the short nontrivial cycles of a
   restricted lattice and completes each to the lightest logical operator
   above it.

If the search does not finish within a minute per color, the page shows the
range between the bounds, not a value.

## Catalog

`data/` holds every smooth normal subgroup found for the 71 hyperbolic types
with r, s, t between 2 and 8, up to an index bound that depends on the type
(between 500 and 5,000; the page states it under the table): 3,663 tilings.
For 8.8.8 it also lists 185 larger tilings obtained as fiber products of
pairs of those (the tiling of Γ₁ ∩ Γ₂).

- `data/types.json`: the types and their index bounds.
- `data/<r>_<s>_<t>.json`: the rows of one type's table.
- `data/<r>_<s>_<t>/<hash>.bin`: one tiling, as the three generator
  permutations of G acting on itself: 3·|G| little-endian 16-bit integers,
  zlib-compressed.

Limits: L at most 8 and n at most 250,000.

## Running it locally

The page needs to be served over HTTP (it fetches data files and starts a
worker), so opening `index.html` directly does not work:

```bash
python3 -m http.server 8000
```

Then open http://localhost:8000.
