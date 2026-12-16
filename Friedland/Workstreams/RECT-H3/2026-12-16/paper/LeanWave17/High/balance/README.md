# Plücker balancing instead of exact isotropy

Alternative to the first normalization in TORUS §2 and MIXED_GROWTH §1,
used by FORTYEIGHT §3 at 58927f725f961e631b70391e5c009c50cb93fe14.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile after FortyEightUniform in order FortyEightBalanceLP,
FortyEightBalanceStep, FortyEightMinorLP, FortyEightMinorBalance,
FortyEightMinorSupport. Flags -j1 -M3000 -DwarningAsError=true.
Axiom audits are included; independent kernel replay is separate.

M. For every full-spark complex N×ρ matrix A, 0<ρ≤N, there are nonzero
row scalars making all squared maximal minors ≤1. For each subset S of
rows, *some* minor of squared norm 1 contains at most ρ|S|/N rows of S.
The scalar vector is common to all S. This is proved by optimizing the
sum of logarithms of squared minors over the nonpositive part of a finite
affine space. One feasible score bounds the improving set by a compact
box. If all active minors cost more than their share of S, a zero-sum
direction lowers all of them, allowing a uniform improvement. Ordered
tuples avoid any hidden basis weighting.

M. For every matrix with the output condition MaximalBases, even if
other minors now vanish, the code has dimension ρ and N·dim(W)≤ρ|S|
for every subcode W supported on S. Restriction to the surviving
witness minor is injective. This gives the exact support consequence
needed at the balanced limit without a unit tight frame.

O. These finite inequalities and equalities are designed to survive
a limit, but are not by themselves a proof of convergence to the
specialized owner geometry. A common bounded chart, the passage of
the incidence bound to a limit, uniform outside evaluation (8), the
geometric defect argument and interval cover remain separate. This is
not a proof of exact isotropic frame normalization or largeFirst.
