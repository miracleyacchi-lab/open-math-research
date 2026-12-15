# Complete short-third gap eight at a=14

**M+C.** For every integer \(b\ge14\), the strict format
\[
                     (a,b,c)=(14,b,b+8)
\]
has the full original critical tangent rank \(14b(b+8)\), and hence the usual bounded integer-grid witness. This does not claim all gaps at \(a=14\).

**Pinned dependencies.** At 1c6ab03b347ad8dcd8556169a70df77d871b1388, the shared proof trace records the G59 two-width lift in `short-third-two-width-repair-and-seed-atlas/PROOF.md` and its standard integer-grid connection. Its applicability is literal: if the original tangent sum is full with r witnesses at a short-third format, r+a witnesses are full at \((a,b+2,c+2)\). Quoted finite computations use the projected genuine \(\epsilon\)-jet from `quadratic-aspect-and-primitive-negative-path/continued.py`; the minor-to-original-tangent bridge is explained in `bounded-gale-closure-and-extended-negative-routing/BOUNDED_LAST80.md`. The initial widths \(b\le3a=42\) are covered by `quadratic-aspect-and-primitive-negative-path/SHORT_AXIS_3A.md`. The positive seed below uses the pinned `all-canonical-positive-budgets/PROOF.md`. The half-integral seed uses `short-axis-breakpoints-and-first-layer-lanes/HALF_INTEGRAL.md` and `single-centre-cyclic-flow-all-small-numerators/PROOF.md`, §2–4. These paths are inside the RECT-H3 date directory, with fixed repository commit as above.

## Exact arithmetic and seed partition

Here \(L=b+12\), \(b<c=b+8<L\), and \(c<13(b-1)\) at all \(b\ge14\). The real critical rank has the exact decomposition
\[
 f(b)=\frac{14b(b+8)}{2b+20}=7b-14+\frac{140}{b+10}.
\]
Thus the critical budget on each parity increases by exactly 14 over a +2 step except at the crossing of one of the ceiling levels of \(140/(b+10)\). For \(b>42\), that ceiling is 3 for \(43\le b\le59\), 2 for \(60\le b\le129\), and 1 for \(b\ge130\). Therefore the only new critical bases beyond the established \(b\le42\) band are \(b=60,61,130,131\); the parity progression starts at \(b=42,41\), respectively. Their proofs are:

| \((b,c)\) | \(r\) | Certified input |
|---|---:|---|
| (60,68) | 408 | \(E=432=6L\), \(f_{\rm layer}(6)\le E<f_{\rm layer}(7)\): pinned all-canonical-positive theorem |
| (61,69) | 415 | Literal first normalized derivative over GF(1009), seed 1; 2108 columns, 2112 rows, rank 2108 |
| (130,138) | 897 | \(r/c=13/2\), \(E=923=13L/2\): pinned short-third HALF_INTEGRAL theorem. Exact arithmetic replay also checks all 565248 donor cuts over 69 genuine width-2 blocks; minimum slack 0 |
| (131,139) | 904 | Literal nested normalized derivative over GF(1009), seed 1; final 70 columns, 72 rows, rank 70 |

At every intervening or later parity step the exact +14 rule allows G59. This proves the full infinite width range of this gap, not merely the four displayed inputs.

### The nested derivative seed

At (14,131,139), \(E=930,\ L=143\). Initially place 904 labels in 139 third-coordinate groups, 70 of size seven and 69 of size six. Group these further into 34 blocks of profile (two large, two small) and one profile (two large, one small). At the initial actual tangent quotient, form its first-order kernel→cokernel matrix \(D(Z)\) by deforming third factors in direction Z. With \(Z^0\) restricted to the displayed blocks, the exact finite residual kernel/cokernel dimensions are (2,0) in 33 blocks, (4,2) in one block, and (0,70) in the final block. No generic local maximality claim is imposed. Take an independent genuine off-block \(Z^1\); its induced map between the actual residual spaces has 70 columns, 72 rows, and rank 70. Thus \(D(Z^0+\eta Z^1)\) has full rank over the field of rational functions of \(\eta\) by the unit pivot block and its Schur complement. Then use the original rank-one factors \(z_i=e_{g(i)}+\epsilon(Z^0_i+\eta Z^1_i)\). A leading minor in \(\epsilon\), with the derivative now full, certifies the literal original rank. All arithmetic inputs are integral reductions; nonvanishing modulo 1009 certifies nonvanishing in characteristic zero. This does not claim that the global tangent Jacobian was assembled numerically.

### Replay

The standalone `a14_gap8_replay.py` enumerates the four exact parity breakpoints, checks the canonical positive arithmetic, reruns the actual field computation at (61,69), enumerates the finite integer-flow cuts at (130,138), and replays the nested genuine derivative at (131,139). Use `python a14_gap8_replay.py`; `--skip-nested` only omits the last computation. The supplied receipt `a14-gap8.log` collects the first two replays and the independently completed exact nested run with identical fixed code and seed. Finite outputs are separate from the general G59 and half-integral mathematical lifts. No Lean or official acceptance claim.
