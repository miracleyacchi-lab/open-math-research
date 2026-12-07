# Exact overlap with the earlier multi-triple theorem

The new Borel argument should not obscure an existing result. The earlier [multi-triple theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/6995ba2d18c4456b4b85bb2e1eb198bce3d6ed6d/Friedland/Research/2026-12-07/multi-triple-odd-core/PROOF.md), Git blob `5447854ed664471ce6670d11c185635e3070a4a4`, was read again before closing this continuation.

Its assumptions are

`a=2h+1`, `1<=k<=h`, `t=4k-a>=1`, and `10k<=3a-1`.

Its conclusion is exact generic conormal dimension `[D-tq]_+` in the actual common-core construction, where `D=a h^2-k(2a-3)`.

For the present Regime I, substitute

`a=4u+1`, `h=2u`, `k=u+1`.

Then `t=3`, and

`10(u+1)<=3(4u+1)-1` if and only if `u>=4`.

The core dimension is exactly the present

`D=16u^3-4u^2-7u+1=Z`.

Thus the earlier theorem already proves `[Z-3q]_+` for Regime I with `a>=17`. More strongly, [the existing width-one transfer proof, Section 5](sources/WIDTH_ONE_TRANSFER_OF_CONCURRENT.md), Git blob `e160529073dfb5febe1e0ef016eb165b883ed729`, explicitly proves the SAME both-parity threshold `M_e(a)` for that entire residue class. It is not merely a consequence first noticed in the present continuation.

The Borel proof supplies a uniform alternative argument and includes `u=3,a=13`; that first dimension was already proved at every width in the preceding continuation, so it is not a new critical-rank range either. The preceding a=13 torus certificate also already supplies optimal three-row prefixes: its nonzero 376-row square minor includes all three rows from each of the first 125 blocks, and every subset of the rows of an invertible matrix is independent. Hence each initial q<=125 block set has rank3q; the full126-block witness gives rank376. The whole nu=1 series should therefore be described as an alternative uniform proof, not as a previously open simultaneous-rank family.

For Regime II, `a=4u+3,h=2u+2` has `a=2h-1`, not the earlier theorem's `a=2h+1`. Its scalar strip space has dimension three, and its minimal marked count `k=3u+3` exceeds the core width. The previous multi-triple proof therefore cannot be substituted for its simultaneous-row theorem. The new substantive rank advance is the optimal `[Z-3q]_+` result in this Regime II for every `u>=3`, improving the former safe `q>=Z-2` construction to `q>=ceil(Z/3)`.

No claim of first publication or of an exhaustive literature search is made. This comparison distinguishes existing research in the same project from the newly proved step. It changes no mathematical assertion, certificate, proof body, or independent audit of the Borel theorem; it sharpens only the description of its contribution.
