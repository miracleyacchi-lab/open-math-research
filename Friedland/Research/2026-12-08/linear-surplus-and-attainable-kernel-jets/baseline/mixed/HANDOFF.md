# Mixed-map continuation handoff

## Proven results

1. For a pair pencil P0+lambda P1 on W, **universal detection of every
   subspace of dimension at most d** is equivalent to injectivity of the
   finite coefficient matrix T_d on W^d. Unlike the frozen previous test,
   this remains meaningful when dim W>d.
2. The fixed-ambient matrix J_d includes the original pair constraints,
   all repetitions of the original mixed maps, and the actual other-group
   map R. Full column rank of J_d is equivalent to R being injective and
   the universal pair property in the actual quotient H/im R. It is open
   even when the pair local kernel dimension drops under common-factor
   deformation. Constant-rank hypotheses for the other local kernels are
   stated explicitly.
3. A necessary size bound is d dim W <= (d+1) dim(H/im R). Writing the
   quotient dimension as d+s, the special excess e=dim W-d must satisfy
   e <= s+1+floor(s/d). At exact capacity, e<=1. An abstract right singular
   chain attains this bound; it is not claimed as an actual-factor witness.
4. The simultaneous universal property is open on a product of kernel
   Grassmannians. At an all-coordinate long-pair specialization it has an
   exact classification: no invisible cells, disjoint star supports across
   active groups, and coefficient dimension at most one in every cell of
   a group whose desired residual dimension is at least two.
5. Therefore, when every active group has desired dimension at least two,
   the coordinate universal property already requires an injective mixed
   map on the entire special **active-group** kernel sum. It cannot use
   an active dimension drop to bypass that active-sum witness. Inactive
   d_G=0 kernels may jump and are not constrained by this property. To
   infer a full special witness including them, one must separately prove
   that each inactive kernel is zero at the special point. All positive
   pair and quadruple local
   residual dimensions in the square allocation are even, so this covers
   their active configurations. In the recorded generically triple-zero
   case it applies to the active pair/quadruple sum; generic triple
   vanishing alone is not special triple vanishing.

## Files and verification

Main proof: `UNIVERSAL_PAIR_TRANSFER.md`.

Run `python round3/mixed/verify_universal_pair.py` from the workspace root.
The result is `UNIVERSAL_PAIR_CHECKS.json`: 10 abstract sharp-pencil,
20 literal coordinate controls and two inactive-kernel negative controls
across GF(101) and GF(1009), all passed.
The abstract controls verify the fixed-ambient formulation with a genuine
source-dimension jump in linear algebra. The coordinate controls build
the actual original rank-one conormal equations and compare their finite
coefficient kernels with the cell classification. These are formulation
checks; the symbolic theorems do not depend on a finite extrapolation.
The inactive controls use shared actual factors with generic local
dimensions (2,0) and special dimensions (6,6): universal detection on the
active group holds while the whole special source cannot be injected.

Four unchanged frozen source copies and their local hashes/Git blob IDs
are in `sources/` and `SOURCE_PROVENANCE.json`. The earlier directories
were not modified. No remote mutation or formal Lean verification was
performed.

## Remaining obligation

Construct actual shared long factors with J_d of full column rank within
the stated size budget, with all other local dimensions and their joint
map verified. That construction is not supplied. General original mixed
nonvanishing and the assigned Friedland parent remain open. This result
is a transferable exact criterion and a specialization filter, not new
case coverage or a proof that arbitrary receiver planes can be used.
