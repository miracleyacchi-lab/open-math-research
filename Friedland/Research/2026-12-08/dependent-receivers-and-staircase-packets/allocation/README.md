# Staircase packet allocation continuation

The paper proof is `PROOF.md`. It inherits the actual graph-tag collision
packet theorem preserved in `sources/GRAPH_TAG_COLLISION_PACKETS.md`.

The general universal partition criterion is an existing theorem:
Arora–Dwivedi–Tripathi, *Improved Two-Colour Rado Numbers for Linear
Equations with Certain Coefficients*, EJC 32(4) (2025), #P4.63,
[DOI 10.37236/13596](https://doi.org/10.37236/13596), Proposition 6.
It is explicitly attributed, with its quantifiers and equivalent
prefix condition checked against the primary paper.

This continuation records the following specializations and applications.

1. For heights `h=k-1`, total supply `C=sum T_h`, and maximum height K,
   the exact universal receiver capacity is
   `Gamma=1+floor(min_{1<=x<K}(sum T_min(h,x))/x)` when K>=2.
   For K<=1 it is infinite.
2. The minimum is evaluated at one explicit integer quadratic threshold
   per distinct-height interval. This eliminates the scan over all
   packet sizes and requires no allocation search.
3. If all nontrivial heights lie in `[L,K]` and `K-1<=T_L`, the exact
   capacity is N+1, where N is the number of nontrivial clusters. This
   includes equal-size clusters of arbitrary order and clusters whose
   sizes differ by at most one.
4. Without a height-band assumption, the sharp guarantee based only on
   N and K is `N>=1+(G-1)z-T_z`, `z=min(K-1,G-2)`, for G>=2.
   Without any maximum-height information, it is
   `N>=1+binom(G-1,2)`. In particular, any two nontrivial clusters can
   serve arbitrary demands on three receivers, subject to total supply.
5. For a specified demand tuple, `W<=C` and `G_+<=Gamma` suffice,
   where G_+ counts its positive entries. Descending greedy allocation
   is exact at W=C and has total overfill C-W otherwise. All retained
   actual donor, receiver, and point-count assumptions remain necessary
   hypotheses of the geometric application.

The condition is exact for universal coverage, and is a sufficient
certificate for a fixed tuple. A failed certificate need not mean that
the fixed tuple is impossible; this distinction is demonstrated explicitly.
No result here asserts the full Friedland conjecture or optimizes every
original parameter.

## Code and controls

`packet_capacity.py` implements the closed formula, its interval
certificates, the count-only bound, and the guaranteed allocator. Each
assigned packet carries its actual cluster index and first endpoint,
so it can be expanded into the source theorem's edges `(j,l)`, `l>j`.
It does not replace a failed universal gate with an infeasibility claim.

Run the focused exact arithmetic controls with

```bash
python3 verify.py
```

The saved `VERIFICATION.json` records nine named allocation controls,
two interior-minimum checks, a threshold tie, seven count-only endpoint
checks, and the fixed-tuple scope control. These are small implementation
controls. The general proof does not rely on a numerical parameter scan.

Only the Python standard library is required. `SOURCE_MANIFEST.json`
records the inherited proof's source and hash, and `MANIFEST.json`
lists the final artifact hashes. All files were created outside the repo.
