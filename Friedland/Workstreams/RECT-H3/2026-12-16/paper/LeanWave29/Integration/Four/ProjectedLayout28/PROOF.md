# Simultaneous realization of the projected scalar rows

This packet consumes ScalarBins28 and DualMoments28. It realizes the
whole projected interpolation system with **one projection**, not one
projection per bucket. What it does not do is realize this projection
as the quotient by the other plane's actual radial tensors.

Use the notation m=b+D, b=k+D, 0<l≤m, m<kl≤(D+2)m. Let J+2 be the
number of nonempty bins, so (J+1)m<kl≤(J+2)m and J≤D. Number from zero.
Reserve bins J and J+1 for the ordinary arms. For 0≤j<J put

    s_j=floor(jm/l), w_j=s_(j+1)−s_j+1,
    e=b−s_J−J, B_j=e+s_j+2j, a_j=B_j+w_j.

The middle coordinates are the initial indices [0,e) and each interval
[B_j,a_j). There are exactly b of them. Every a_j is omitted from the
middle coordinates, hence supplies a genuine relation via the reversed
Vandermonde dual row of DualMoments28. All marker indices are below m;
J may be smaller than D. The middle rows span by duality with their
assigned rows.

Write q=floor(m/l), u=q+3. The widths of the first J+1 bins are q+1
or q+2. The final two direct widths satisfy w_J≤e and w_(J+1)+1≤e.
Assign the final direct bin to the direction of deformation. Its seed
therefore vanishes even in the last initial coordinate. The completed
pulse of marker a_j annihilates every other derivative block, as well as
the initial seed: there is at least one silent position before each
active block, and the pulse reaches at most one position further back
than that block's first index. Inside its own block the x-th coefficient
is multiplied by t_i^(q+2−w_j+x). This is the prescribed polynomial row
times a known nonzero power.

All derivative blocks use one scale r. The other direct bin is unchanged.
The final direct bin is changed by r times one fixed error row. The
already-proved scalar interpolation is injective at r=0 after the active
derivative rows are normalized. Symmetric.pencil gives a single **nonzero**
r for this normalized system. The marker scale and all node powers can
now be cancelled legitimately. The theorem Shape.layout returns nodes,
test vectors, actual spanning middle rows, genuine relations, and one
pair of projection matrices Q giving Separate, i.e. simultaneous
injectivity on the full k by l space.

This simplifies the multi-scale limit in EVEN_FOUR §2. No conclusion
about the opposite radial chart or the global tangent map is included.
