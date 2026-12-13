# Actual multipole completion and transfer for rectangular H2

The formal target is [the last H2 here](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean). It requires $5\le b<c<2(b-1)$, $r=\lceil3bc/(b+c+1)\rceil$ and actual coordinates in $\{0,\ldots,6bc\}$ chosen before the universally quantified complex tensor. The previous [selected-pole proof](../selected-single-pole/PROOF.md) reduces this goal to the outside and narrow cases.

## What the new formal argument proves

Let $s,t$ be the left and right lists of path lengths and $V$ the residual space of the original conic map. For a finite set of poles $\lambda_i$ and fixed left matrices $L_i$ define
$$
  T_p(X)=\sum_i L_i X N_p(\lambda_i),\qquad
  N_p(\lambda)=Q_p\operatorname{diag}((x_p-\lambda)^{-1})B_p.
$$
All the right moments use the **same** chart $p$. In [Multi.lean](Multi.lean) each summand uses the polynomial numerator already available in the single-pole proof. Multiply the numerator for $i$ by the product of all denominators except $i$. On the simultaneous regular locus the resulting matrix represents $T_p$ times a single nonzero scalar. This clears denominators before taking a rank. Stacking those rows with support restrictions computes the dimension of the intersection of the kernel of the sum with each support subspace. Ranks of the summands are never added.

Assume $s_g-t_h\le3t_h+1$ for every pair of paths and that some regular right chart gives a kernel of dimension at most the number of right labels. The original path detector handles the empty support. The new cleared matrix, permutation invariance and the earlier simultaneous-open and linear Hall arguments now give one regular chart and one scalar test at each right label separating the kernel. This is `ActualGenericCompletion.joint_tests`.

In [Poles.lean](Poles.lean), `PoleRepairLift.spans_of_free_poles` takes the single direction $w(x)=\sum_i(x-\lambda_i)^{-1}$. The coincident-node terms vanish by the shared diagonal equations. Linearity of divided differences and the rational projection formula give precisely the negative of the projected sum, which has the same vanishing equation. The earlier deformation at finite nonzero parameters produces the original tangent witness.

In the binary case take $A,G,B,D$ groups of lengths $1,0,1,0$, respectively. The left source is indexed by the long inputs and the right target by long outputs of the dual presentation. Restrict to rows indexed by the short left paths. The old paired map vanishes there. The path bound holds automatically. Extend the shared right nodes to the left label set, avoiding every pole simultaneously. Assuming the left realization open at these nodes, its nonzero polynomial meets the open of separating diagonal weights on the same label space. Applying the preceding two results gives `spans_of_joint_chart` and reindexing gives `JointWitness.of_data`.

## Precise remaining hypotheses

The exact implication `JointWitness.exact_of_joint` retains three arguments.

* `higher` is the outside-strip residual case with a nonzero common quotient after the previously proved exclusions.
* `binary` asks for the simultaneous left realization open and a single right chart with small enough kernel in the remaining full-owner zero-quotient cases.
* `narrow` asks for those data for local unbalanced blocks with $(A-G)D>p$.

These are sufficient conditions. In particular, `LeftOpen` is stated uniformly at all distinct admissible nodes. The paper argument works with common generic opens and, in some cases, extra unowned-label directions. This file supplies no implication from those arguments to this stronger uniform formulation. The prior two-input endpoint is retained for those cases. See the [outside-strip proof](../../../RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md), [extra-label argument](../../../RECT-SHARED/2026-12-12/second-stage-kronecker-extra-label-repair/PROOF.md) and [narrow-strip paper](../../../RECT-SHARED/2026-12-12/unbalanced-chain-complete-h2-paper/PROOF.md).

## Reproduction

From a clean repository root, generate the base into a fresh directory and then the compact body.

```bash
d=$(mktemp -d)
p=Friedland/Workstreams/RECT-H2/2026-12-13
python3 "$p"/selected-single-pole/build.py "$d"/RectPole.lean
python3 "$p"/joint-moment-lift/merge_poles.py "$d"/RectPole.lean "$d"/RectJoint.lean
cp "$p"/joint-moment-lift/{Multi,Poles,RectAudit,JointCheck}.lean "$d"/
export LEAN_PATH="$d:$(lake env printenv LEAN_PATH)"
for name in RectJoint JointCheck; do
  lean -j1 -DautoImplicit=false -DwarningAsError=true --root="$d" -o "$d/$name.olean" "$d/$name.lean" || exit 1
done
leanchecker RectJoint
```

The independent component order is RectPole, Multi, Poles, RectAudit. The compact proof body is 522,658 bytes, SHA-256 `4fe03d577117a294630e5829b60092a15f8bebe6d24e4295035215bc1995d64b`. The ordinary size cap and code-only scan apply to the body before the unresolved constructions are added. This is not a submission.

## Generic choice of shared nodes

[generic.py](generic.py) adapts the previous body to work over a principal open of right parameters. This addresses the quantifier difference in the uniform version above. In the proof of `exists_repaired_scalar_tests` apply simultaneous maximality to the original support matrices with the nonzero polynomial $Q U$ in place of $Q$. This produces one point with both factors nonzero. The rank bounds still compare to **every** parameter. Consequently the comparison points for the kernel dimension, the empty support and the permutation argument need only satisfy $Q\ne0$. There is no invariance requirement on $U$.

In the resulting `LeftOpen`, for each indexing of the labels we specify $U\ne0$ on the right chart. At every regular point with $U(p)\ne0$ the left construction may choose extra nodes and a nonempty principal open in the left weights depending on that point. Right parameters, left weights and the eventual tangent direction now use the same shared nodes. The proof still needs the actual left construction on this open and one rank witness for the same list of pole matrices. Neither premise is supplied by changing the order of selection.

Generate the variant with `python3 -B "$p"/joint-moment-lift/generic.py "$d"/RectPole.lean "$d"/RectOpen.lean`, then copy OpenCheck.lean and use RectOpen and OpenCheck in the build commands above. The two body variants define the same names and are meant to be checked separately.

## Measured compact variant

The generic-open version RectOpen.lean is 521,392 bytes with SHA-256 `014967e2c9020053c8b9051406d42776e88120a1f85d77ad86e15f33a45ca4b4`. This leaves 2,896 bytes under 512 KiB **before** any additional construction or submission wrapper. It passed strict Lean 4.33.1 and the upstream code-only lint. The separate uniform Multi and Poles passed leanchecker. The earlier 522,658-byte uniform concatenation is included as an alternative generator only. OpenCheck confirmed definitional equality with the transcribed official proposition and the axiom list of the conditional endpoint. The complete RectOpen module also passed leanchecker. The higher, binary and narrow premises remain open.
