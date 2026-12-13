# Two ranges and the exact matrix of a joint repair

[Parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean) · [Underlying path constructions](../unequal-and-capacity/PROOF.md) · [Original common chart](../joint-moment-lift/PROOF.md)

Let $5\le b<c<2(b-1)$ and $r=\lceil3bc/(b+c+1)\rceil$. The conclusion here uses $r$ triples on the prescribed grid, chosen before the arbitrary complex tensor. Neither of the two ranges below requires a pole prescription.

## Width difference

Put $s=c-b$, $u=2b-r$, $k=2r-3b$, $R=r-c$, and $J=3c-2r$. Width difference one is the existing adjacent theorem. For $s\ge 2$ the path parameters are positive. Unequal quotients are already covered. For equal quotients, the remaining dimension is

$$ (u\bmod k)(J-R\bmod J)\le(k-1)J.$$

By $k+J=3s$ and $2r=3b+k$, setting $x=2k-3s$ gives

$$4((k-1)J-r)=3(3s(s-1)-2b)-x(x-1).$$

Every integer $x$ satisfies $x(x-1)\ge0$. Thus $3s(s-1)\le 2b$ suffices for the existing capacity theorem. This proves [GapBound.near](RectBand.lean).

At $c=2b-3$ the numerator exceeds $(b+c+1)(2b-2)$ by $b-4>0$. Hence $u\le1$ and the remaining dimension is at most $J\le r$. This proves GapBound.last.

## Common poles in the binary chart

[Compression.lean](Compression.lean) implements the restriction used in the [shared pole paper](../../../RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md). For left multiplicities $a,g$ and right multiplicities $u,d$, place $Z\in\mathbb C^{a\times d}$ on the high left inputs and low right outputs of the paired operator, with all remaining entries zero. This enters the kernel by floorZeroFill_paired. Reading the same entries recovers $Z$. The domain and codomain both have dimension $ad$ by floor_zero_residual_dimension, so this map is a linear equivalence.

For the left matrices $L_i$ let $M_i$ be their high input columns. Let $N_i$ be the submatrix of the actual right pole moment on the low output rows and high input columns. The single-block identity follows by expanding both matrix products over the dependent sum types. The zero-length input groups disappear and the surviving indices are singletons. Consequently projected_apply gives exactly

$$Z\longmapsto\sum_i M_i Z N_i.$$

All moments use one right chart parameter. Every right input is a high input. Restricting to these output coordinates therefore loses no test. The linear equivalence restricts to an equivalence of kernels, and nullity proves equality of their dimensions. In particular the numerical test becomes a bound of $4u+d$ on the nullity of this explicit map. The theorem reduce proves the equivalence in both directions.

The exact H2 implication exact_of_reduced still needs witnesses for higher equal floors and two sources of joint data in the binary cases. The chart conditions include the left open locus and regularity at all poles. No independent choice of right moments is assumed.

## Reproduction

Generate RectOpen.lean using [the preceding instructions](../joint-moment-lift/PROOF.md). In a fresh directory with that compiled module and the pinned Mathlib, copy Compression.lean, RectBand.lean and RectFinalCheck.lean. Build in that order with Lean 4.33.1, one thread, automatic implicit variables disabled and warnings treated as errors. The seven axiom reports are limited to propext, Classical.choice and Quot.sound. This is a research extension of the compact body. The combined source exceeds the ordinary one-file limit.
