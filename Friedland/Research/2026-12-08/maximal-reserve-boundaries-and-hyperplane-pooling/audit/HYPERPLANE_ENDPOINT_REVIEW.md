# Independent review of the hyperplane endpoint pooling theorem

2026-12-08. Reviewed source:
`../joint/HYPERPLANE_NORMAL_POOLING.md`, SHA256
`09e6790694583dfaec97c95b914a1a5c9c0410d0a53631c275419abde8b575c0`.
Review result: the displayed proof is mathematically consistent under its stated
hypotheses. The original assigned square parent remains OPEN.

## 1. The direct normal computation is valid

For `d>=2,b>=3,t=(d-1)(b-2)+1`, one has `t>=d` and `t<db`.
Fix a marked label `i`. After annihilating its A- and B-tangent directions,
the normal equations live on dimensions `(d-1,b-1)`. The other `t-1`
projected pairs are independent generically: each projection of the other
actual pairs can be prescribed independently and a distinct-coordinate witness
has the required nonzero minor. Thus `dim N_i=d-1`.

Adding the kernel equation for evaluation at `y_*` reduces the quotient to
dimensions `(d-1,b-2)`. There are exactly `(d-1)(b-2)` independent projected
pairs, so the kernel is zero. Therefore the evaluation image is exactly
`x_i^perp`, not just a subspace of that dimension in an unrelated parameter
space. The nonempty rank opens for finitely many labels intersect. This direct
proof does not require the full F062 marked-batch theorem.

## 2. The combined actual image map is dominant

All first vectors `x_i` are independent parameters. The open where all normal
computations hold is dense in the irreducible actual-pair space; projection to
the `x_i` coordinates is consequently dominant. Sending nonzero `x_i` to its
annihilator is the standard identification with the hyperplane Grassmannian.

When free columns occur with nonzero remainder `q`, the previously pinned
actual free-plane lemma applies precisely under `k>=d-q` and
`w>=max(2,q)`. After fixing a generic actual-pair tuple and common `y_*`, its
independent `Y_j` variables give a dominant product map. Combining the
dominant projection in the previous paragraph with this fiberwise product
dominance proves dominance onto the product of all marked hyperplanes and all
free `q`-planes.

This is the appropriate way to combine the normal-rank opens with the
coordinate-plane witness. It does not require literal coordinate hyperplanes
to satisfy all the generic marked equations at the coordinate specialization.
The coordinate construction establishes a nonempty open of good image tuples;
dominance supplies a nonempty pullback in actual parameters.

## 3. Every prefix and both exceptional zero cases are accounted for

The cyclic incidence allocation uses each coordinate at most once within each
subspace and balances coordinate counts. One common full-spark Vandermonde
coefficient matrix therefore gives rank `min(dJ,sum dimensions)` for every
prefix `J`; finitely many required minors coexist.

For the first `ku` free probes, each completed free-column system has full
row rank `dk`; hence every partial list of its `d`-row probe blocks also has
full row rank. The initial stage cannot saturate prematurely, since the marked
residual has dimension `t(d-1)>0`. The next pooling stage then has exactly
`t(d-1)+uq` variables, yielding `min(dE,D0)` for all total prefixes.

If `u=0`, free-plane dominance is unnecessary. If `q=0`, the initial probes
kill the free columns completely and only the independently variable marked
hyperplanes remain. Both branches are correctly stated without the other gates.

For `b-3=ell*d+q`, direct substitution gives
`k=ell+2,w=ell*(d-1)+q+1`. When `q>0`, the w gate is automatic and the only
remaining one is `ell+q>=d-2`.

## 4. Original-format corollary and literature scope

For odd `d>=5`, the displayed choices
`b=d+1,t=d^2-2d+2,g=(3d-1)/2,a=gd,c=(d+1)t/2,r=gt`
satisfy both exact budget identities. The local conormal vanishes with
`E=(g-1)t`, and all local maximal-minor opens coexist on the common global
actual-factor space: the local projection retains arbitrary own factors and
arbitrary external long-factor pairs. Thus the full original tangent matrix
spans, and the parameter dimension bound yields the stated generic rank.

The sorting inequality follows, for example, from
`2(c-a)=(d-1)(d^2-3d-2)>0` for `d>=5`. The critical-range margin is
`(a-1)(b-1)-c=d^3-d-1>0`. The original maximal-minor degree bound is `2abc`,
so the product-grid argument has the required quantifier order.

No literature priority is claimed. In particular the listed `d=7` example
`(8,70,148;r=370)` falls under the even-factor perfect case recorded in
Friedland §5, equation (5.9). The `d=5` and `d=9` examples have only one even
factor and do not follow from that single criterion; this does not establish
their novelty relative to all literature or the whole archive.

The proof still requires independent marked third factors `t<=c`. It cannot
be substituted for the dependent-column mixed-square lemma. The distinction
is stated correctly in the theorem and conclusion.

## 5. Verification scope

The source code `../joint/verify_hyperplane_pooling.py` was inspected: it
constructs actual pair constraints and evaluations, and its literal derivative
implementation generates independent three-index directions without loading
computed normal bases. Its JSON report was read. This reviewer did not rerun
that complete suite and does not report it as an independent replay.

The separate `verify_normal_batch.py` controls performed by this reviewer do
include actual marked normal calculations at `h=d-1`, as part of 220 systems
and 758 batch ranks. These support the direct normal-image interpretation but
are not a substitute for the symbolic dominance and common-parameter proof.

No geometric Lean proof, official submission, complete square-parent solution,
or all-dimensional conclusion based solely on finite testing is asserted.
