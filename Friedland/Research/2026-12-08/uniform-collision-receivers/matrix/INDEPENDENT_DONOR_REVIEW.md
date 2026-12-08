# Independent review of repeated donors and localized receiver jets

2026-12-08 JST. **PASS as a paper proof with fixed exact certificates.**
This review does not assert geometric Lean verification.

| Reviewed file | SHA-256 |
|---|---|
| `REPEATED_PAIR_DONORS.md` | `2d9e06f3d04fb7999e6c1d5a614fc9262010d8bfd1149b14ddedd17c265db1f5` |
| `TAGGED_TRIPLE_RECEIVER.md` | `cee5bfa466dd37ca8bd4be7ed472a5958cf56f0800947d42af642929d0d5fbe2` |
| `DONOR_COLLISION_TRANSFER.md` | `84ec7489573ba31b1d49411d24a8b9cac41db4f381966e47b055e8776b0625d5` |
| `MULTI_RECEIVER_DONOR_CRITERION.md` | `557928d87e9cacd0e51d31b2e75e0f8b286f636ae8057d82ea042c8dc6880af1` |

## Repeated-slope donor lemma

The coordinate normalization uses only independent own long lists, an
open condition when `t<=m`. The conormal table is exact: diagonal entries
vanish, different-cluster head cells vanish, same-cluster head cells have
one common annihilator direction, each strip cell has one direction, and
the core cells have two. Its dimension is `2m(m-t)+sum n_j(n_j-1)`.

The cyclic shift by the largest cluster size avoids every cluster under
`2 max n_j<=t`. The strip probes therefore pair two independent
annihilator covectors, and the permutation covers each strip coordinate
exactly once. After strips and core have been removed, pairing the head
cells across different cluster colors is valid under
`2 max b_j<=sum b_j`. Pairing opposite halves of the contiguous color
list proves existence explicitly. Each resulting rank-one probe contains
two cross-cluster corners, but both vanish by the original own equations;
the two surviving weights are independent. Thus every prefix gains two,
including prefixes before the final saturation count.

The exceptional one-double-pair case is correctly excluded from this
balance lemma. Its separate fixed donor certificate supplies the only
use made of that case in the all-G application.

## Tagged triple receiver

I checked each block count against the earlier actual overmarked square
tile theorem. For `m=3n+6`, the own count is `3n+7=m+1`. Ordinary diagonal,
ordinary-ordinary and ordinary-anchor coranks are respectively 6, 9 and
15; the anchor `(6,7)` corank is 17. Filling all sectors except two anchor
dimensions uses
`2n+3n(n-1)+10n+5=3n^2+9n+5=m^2/3-m-1` external probes.
The two tags can be assigned to two of the five anchor probes. Their
cross tensors remain in that anchor, so the finite `106 -> 108` rank
certificate has exactly the required meaning, with a single common u.

The actual source of `tagged_cross_template.py` includes all three own
arms and all first-only external arms. I independently reconstructed its
rows from the saved factors with Kronecker products and a separate modular
elimination routine, without importing its rank code. At both 1009 and
1013 the tagged triple ranks are `106,108` and the one-pair donor rank is
72. See `../literature/check_donor_certificates.py` and its saved JSON.
Integer representatives and nonzero pivots justify characteristic-zero
nonvanishing; no modular rank failure is used as an upper bound.

## Shared factors and simultaneous transfer

The two cross identities are literal differences of a long arm at the
moving donor point and a long arm at its stationary partner. Division by
the common nonzero deformation parameter preserves membership in the
original tangent span. Because pairs are disjoint, all specified first
factors can move simultaneously.

At the pure first-factor splitting, all first arms are still present at
every label. The annihilator is therefore exactly the direct sum of the
local receiver kernels and the donor kernel. Donor saturation removes
the latter. A jet routed to one receiver has first support only there,
so the joint kernel map is block diagonal. A nonzero zero-parameter
minor of the appended polynomial matrix gives a nonzero-parameter
original tangent witness.

The common-parameter-space argument is valid. Donor slope equalities
constrain donor first factors but leave all long pairs free. A receiver's
external first-only equations do not use those donor first factors.
Its two tagged long pairs are therefore unrestricted external variables.
Each local nonzero minor pulls back to a nonzero polynomial on the same
irreducible parameter space, with independent receiver u parameters.
Different local witnesses need not be the same numerical specialization:
the finite intersection of their nonempty opens supplies the required
single shared tuple.

Finally, for `G>=2`, `t=2G+3`, `h=G`, `b=2G` and
`E=3G^2+4G=m h+b/2` give exact donor saturation. The tagged receiver
hypotheses hold for every `m=3(G+1)>=6`. The separate fixed certificate
handles `G=1`. Thus the all-G construction follows with its stated point
budget and no unproved joint-rank assumption.

## Multiple tagged anchors and the all-dimensional donor criterion

The appended multi-anchor theorem and `MULTI_RECEIVER_DONOR_CRITERION.md`
also pass review. For v anchors, the remaining `(m-6v)/3` ordinary blocks
give exactly `m+v` own marks. Every ordered cross between two distinct
anchors has dimension 108 and 84 independent own-arm conditions, hence
corank 24. The added fixed certificate verifies all eight external
prefixes, with ranks `84,87,...,108`, at both primes. I independently
reconstructed this new cross template from its saved factors with the
same separate Kronecker/elimination checker. The saved independent
result now contains six certificates in total; the four earlier results
were retained, and only the new cross certificates required this update.

Each anchor diagonal leaves two dimensions and contains its assigned
two tags among its five probes. All other sector dimensions are
divisible by three, so the total external count is exactly
`E0=(3m^2-(m+v)(2m+1)-2v)/3`. The bound `m>=6v` ensures that enough
external labels exist to include all `2v` tags. Their cross jets have
disjoint anchor support. The common-factor opens retain the same
parameter types when several anchors share cross conditions.

For additional external arms, select the E0-label subset containing all
tags first. Its already injectively detected conormal contains the
conormal after the extra arms. Thus the theorem correctly asserts
injection without assuming a particular exact dimension for that smaller
kernel.

In the general criterion, each donor has `p_l>=2` double clusters and
`t_l-2p_l` singles, so both balance conditions hold. Its explicit
saturation inequality is exactly the repeated-slope formula. The total
pair supply `sum p_l>=Gv` permits disjoint assignment of v pairs to each
receiver; all tags remain external labels for their receiver. The
receiver external count is at least E0 by `r>=r0`. The previous common
parameter-space and localized-transfer proof therefore applies without
new assumptions. I independently recalculated every integer equality
and the expected ceiling for `(a,m,r)=(27,36,361)`, including
`gcd(361,36)=1`. This is an illustrative application of the proved
criterion, with no asserted literature priority.

## Accepted scope

The reusable achievements are the repeated-slope donor interpolation
lemma, the tagged two-cross receiver theorem and the actual localized
transfer construction. The rank of `(m-1,m,m)` for `3|m` was already known
and is explicitly excluded from new coverage claims. This construction
does not prove the earlier restricted family with one common mixed point,
and it does not automatically supply donor or receiver hypotheses for
arbitrary critical widths. Those limits are stated accurately.
