# Two exact small-axis gap closures by genuine Hamiltonian normalization

**M+C.** Let \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\),
\(t=c-L\), \(R=\lceil abc/(L+c)\rceil\), \(E=ab-R\).
The following formats have full critical tangent rank and a bounded integer-grid witness.

1. **Every** \(a\in\{5,6\}\), \(1\le t\le20\), without a condition on \(b\).
2. The **97 specific triples** \((a,b,t)\) in the field `t_ge_21` of `gap_data.json`. They have \(t\ge21\). The completeness of this list relative to any larger region is deliberately *not* assumed; a separate covering argument or sieve must justify that implication.

The proof uses one general cluster rule, a finite arithmetic covering, exact local ranks where this rule's analytic branch is insufficient, and two *joint* residual rank certificates. There is no claim of unrestricted H3 from these results alone.

## Dependencies

All paths here are relative to `Friedland/Workstreams/RECT-H3`, pinned at
`460ee1606f18e241b197b20950df43c90e6314b1`.

- `2026-12-16/affine-fiber-and-split-global-ranks/SPLIT_GLOBAL.md` §2 and `2026-12-16/all-large-first-axes/SECTOR.md` §§1–3 for the genuine radial quotient, slope collision, path lifting and private-middle pooling. We work out the specific rule below. **No large-axis hypothesis from the numerical sector theorem is invoked.**
- `2026-12-16/interior-switches-and-wide-diagonal/CUBEROOT.md` for its original (not augmented) normalized rank in middle dimension \(k\) when \(p\ge k+3\) and \(d+1\le k\), with all \(p\) labels selected.
- `2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md` for the four-owner bound and direct rounding gate. `2026-12-16/core-seam-and-repeated-eigenslot/PROOF.md` for the two earlier finite windows.
- `2026-12-15/all-canonical-positive-budgets/PROOF.md` including the equality inputs, `2026-12-15/omitted-label-and-gale-displacement/LEDGER.md` for even cyclic divisibility, and `2026-12-15/anchored-double-centre-three-width/PROOF.md` (G60-R including its cited inputs) for reduced denominators 1 through 3. These gates are also identified in `2026-12-16/inclusive-boundary-and-narrower-box/residual_sieve.py`; the catalogue itself is not their proof.

## 1. Genuine rows and their simultaneous realizability

Number the \(a\) owners cyclically from zero. Give them \(0<M_h<b\) labels with \(\sum M_h=R\), and use the full destination \(f=h+1\). Put
\[
 K_h=b-M_h,\quad d_h=M_h-K_{h+1},\quad
 e_g=c-M_g-M_{g-1},\quad N_g=R-M_g-M_{g-1}.
\]
The replay requires \(\min M\ge\max K\), \(0\le d_h<\min K\) and \(e_g>0\).
For a source \(h\) denote the columns of its middle basis \(Y_h\) by \(y_i\), its third vectors by \(z_i\), its full slopes by \(s_i\) and its other velocities by \(v_{ig}\), \(g\notin\{h,f\}\). The \(s_i\) are pairwise distinct within that source. Write \(P_g\) for a surjection with kernel \(\operatorname{im}Y_g\), and \(Q_g\) for the quotient by the third columns of owners \(g,g-1\) in that order. We use the open chart where the latter columns are independent and the full maps \(P_fY_h\) are onto.

Start with first factors
\[
 x_i=\mathbf e_h+\delta\Big(s_i\mathbf e_f+
 \epsilon\sum_{g\notin\{h,f\}} v_{ig}\mathbf e_g\Big).
\]
At \(\delta=0\) the third arms cover the discarded \(\operatorname{im}Y_g\) fibers, and the middle arms fill the own third labels. At label \(i\) subtract the middle arm with direction \(y_j\) from the third arm at \(j\) with direction \(z_i\), then divide by \(\delta(s_j-s_i)\) for \(j\ne i\). On the full block these give \(P_fy_j\otimes z_i\); the ordinary first-arm row gives \(P_fy_i\otimes z_i\). Thus the full labels fill the rest of the discarded third space at \(f\). For \(w\) a row of a kernel basis \(W_h\) of \(P_fY_h\), combine the differences with coefficients \(w_j\) and the ordinary row with coefficient \(w_i\). The full component vanishes. Divide by \(\epsilon\) and take the limit. In the remaining direct sum \(\bigoplus_g \mathbf C^{K_g}\otimes\mathbf C^{e_g}\), the actual rows are:

- independent choices of ordinary first-arm rows \(P_g y_i\otimes Q_g z_i\) supported at any single \(g\notin\{h,f\}\);
- one **joint** row per label \(i\) and basis row \(w\), whose component there is
\[
 \sum_{j\ne i} w_j\frac{v_{jg}-v_{ig}}{s_j-s_i}\,P_g y_j\otimes Q_g z_i. \tag{1}
\]

The limits are taken in the order \(\delta,\epsilon\) and use actual rows, so full rank here is sufficient. In particular one may not replace components of a joint row by independent rows unless a further operation proves that replacement.

For the clustered test use nonnegative integers \(p_{hg}\) with \(p_{hh}=p_{h,h+1}=0\) and \(\sum_g p_{hg}\le M_h\). Assign disjoint label groups of these sizes; unassigned labels form a waste group. In each group \(A\), take \(s_i=\lambda_A+\eta u_i\) with distinct centers within the source and distinct \(u_i\) in each group. Take \(v_{ig}=\eta v_i\) only for the assigned target, zero otherwise. In (1) the limit \(\eta\to0\) kills cross-group terms. It retains exactly the within-group divided differences at the assigned target. Waste labels need only their ordinary rows. This also works for \(d_h=0\), when no derivative is used.

For each **fixed** target the free projected columns \(P_gY_h\) and normalization kernels for all exterior sources \(h\notin\{g,g-1\}\) are simultaneously realizable on a dense open as in SECTOR §2. Briefly, removing \(g,g-1\) leaves the path from \(g+1\) through \(g-2\). Prescribe generic surjective projected columns, and lift the first owner. The prescribed \(d_h\)-plane maps into its middle span with dimension \(d_h\) and generically projects injectively since \(d_h<K_g\). Adjoin to that image a complement of the current span in the entire middle space to obtain the next span. Its dimension is \(d_h+b-M_h=M_{h+1}\), and its intersection with the current span realizes exactly the desired kernel. The complement's projections can be varied freely by adding current-span vectors since that span projects onto the target. Hence the next span can project onto the target, and an ordered basis realizes the next prescribed surjection. Continue through the omitted end owner \(g-1\). Exterior third labels project freely. Sparse or rank-deficient local witnesses are used only to show a nonzero minor in these free variables, then perturbed into the open conditions. For all targets the actual basis, third, slope and velocity family is irreducible. Thus their finitely many nonempty rank opens intersect. No simultaneous special choice of every target's auxiliary coordinates is asserted.

## 2. A mixed short/long cluster rank rule

Suppress \(g\), writing \(K=K_g,e=e_g\). For each active group put \(p=p_{hg}\), \(n=d_h+1\); require \(2\le n\le p\). In this target test alone specialize the kernel to the ones kernel on those \(p\) coordinates, meaning choose an \((n-1)\)-plane there and extend it by zeros on the other coordinates. The active group's rows are its \(p\) ordinary rows and its \(p(n-1)\) genuine derivatives (1). The \(B=N_g-\sum p\) remaining ordinary rows have independent freely chosen pairs of projected factors, so raise rank by one each until full: decomposable vectors span the ambient space and hence cannot all lie in a proper subspace.

**Short groups \(p<e\).** Give each such group \(n\) private middle coordinates. Put the first row of its projected column array equal to all ones and choose the others to send the kernel plane isomorphically to the remaining \(n-1\) coordinates. Use \(v_i=u_i\). Each divided difference is one; adding the ordinary row times \(w_i\) supplies the diagonal. Thus each active label gives the full \(n\) middle directions. Independent third labels give exactly \(pn\) dimensions. The same argument handles \(p=e\) in exactly \(n\) coordinates.

**Long groups \(p\ge e\).** For \(p>e\) require \(p(e-n)\ge3e\), equivalently \(p-\lceil pn/e\rceil\ge3\). Write \(pn=ke+r\), \(0\le r<e\). We have \(k\ge n\). At \(k\) private middle coordinates the ordinary-plus-derivative system has rank \(ke\), and if \(r>0\), at \(k+1\) coordinates it has rank \(pn\). This is precisely the original CUBEROOT result with \(M=p\); the \(p=e\) case instead has \(k=n,r=0\) and uses the preceding elementary construction.

Let \(H=\sum_{p<e} n\) and require \(H\le K\). Pool the long groups in \(K-H\) middle coordinates: grant each \(k\) private coordinates, capping the last allocation if these already fill the space by projecting its full-rank witness. Otherwise let \(u\) common middle coordinates remain. Each group with \(r>0\) may use one additional common direction there. The two open ranks at \(k,k+1\) hold together, so after annihilating its private projection the group's residual row subspace has dimension \(r\) in that direction. It can be moved to any \(r\)-plane by a third-basis change on that group's labels alone. Concatenate cyclic intervals of lengths \(r\) on the \(e\) third coordinates, using full-spark middle directions in the \(u\)-space. Each third coordinate occurs either \(\lfloor\sum r/e\rfloor\) or \(\lceil\sum r/e\rceil\) times, so the common rank is \(\min(\sum r,ue)\).

Consequently the following **sufficient** inequality genuinely fills this target:
\[
 B+\sum_{p<e}pn+\min\left\{\sum_{p\ge e}pn,(K-H)e\right\}\ \ge\ Ke. \tag{2}
\]
The first method in `gap_cluster.py` verifies this explicitly, not just the weighted derivative budget. The alternating-cycle search restricts to at most 16 orders and finitely many offset patterns solely to discover witnesses. Every returned allocation is checked independently. The ten sparse multiedge discoveries and the remaining locked cases in the data are likewise checked as concrete integer arrays; no search completeness or optimization solver is a premise.

**Local finite alternative.** When the analytic conditions or (2) fail, the locked cases may instead certify the actual pooled active matrix directly over \(\mathbf F_{1009}\). For the ordered list of \((p,n)\), take the seeded columns \(Y_i,Z_i\), a verified \((n-1)\)-row full-rank sum-zero matrix \(W\), slopes \(u_i=i\) within each group indexed from zero, and seeded values \(v_i\). Stack the rows \(Y_i\otimes Z_i\) and
\[
 \left(\sum_{j\ne i}W_{\alpha j}(v_j-v_i)(j-i)^{-1}Y_j\right)\otimes Z_i .
\]
No denominators vanish because \(p\le100\) in this branch. The computed rank must be at least \(Ke-B\). This is a rational specialization reduced modulo a prime and gives a characteristic-zero minor; it is not an empirical extrapolation. Each normalized test is lifted by §1 and the free ordinary completion above. Across the low and listed claims there are 203 such tests, with 195 distinct matrices; their exact rank, demand and row-major unsigned little-endian 16-bit entry hashes are recorded in `gap_cluster.log`.

## 3. Two joint certificates before any slope collision

For \((a,b,c)=(6,39,70),(6,42,76)\), `joint.py` uses (1) directly. All blocks of every derivative row **share** the original \(y,z,s,v\) and the actual kernel \(W\). Work modulo 1009 on the fixed charts
\[
 Y_h=\begin{bmatrix}I\\D_h\end{bmatrix},\qquad P_h=[-D_h\ I].
\]
Use the displayed balanced \(M_h=\lfloor(h+1)R/a\rfloor-\lfloor hR/a\rfloor\). All \(D_h,Z_h,(v_{ig})\) are generated by the recorded seed. Full slopes are \(s_i=i\). The right-null routine verifies an invertible leading square chart on \(P_fY_h\), and on the transpose of every stacked third array \([Z_g\ Z_{g-1}]\); the two resulting null bases are respectively \(W_h\) and the rows of \(Q_g\). The latter are quotient maps, not independently sampled third coordinates. The ordinary rows are supported at one block; (1) is stacked horizontally, never duplicated. The certified sizes and ranks are

| \((a,b,c)\) | \(R\) | rows | columns = rank |
|---|---:|---:|---:|
| \(6,39,70\) | 145 | 1934 | 1929 |
| \(6,42,76\) | 157 | 2251 | 2249 |

At each step the elimination selects an invertible panel of at most 64 columns, checks a modular inverse, and passes to its Schur complement. The floating matrix products compute **exact integer sums** of at most 64 products of nonnegative integers below 1009, bounded by \(64\cdot1008^2<2^{53}\), in binary64; no rank decision uses a tolerance. Equivalently replace these products by int64 matrix products. All field and panel inverses and all slope denominators are units; the nonvanishing thus lifts to the rational chart and back to actual tangent rank by §1. Hashes of the full joint matrices are in `joint.log`.

## 4. Exhaustion and replay

For \(1\le t\le20\), the earlier windows cover \(a=5,b\le40\) and \(a=6,b\le30\). The four-owner theorem handles \(2b>(at-1)(2a-4+t)\). Thus only the **finite closed intervals**
\[
 b_0(a)\le b\le\left\lfloor (at-1)(2a-4+t)/2\right\rfloor,\qquad b_0(5)=41,\quad b_0(6)=31
\]
remain. The 22,258 cases are exhausted by the replay. Every prior branch checks the exact conditions: four-owner \(R=\lceil a(2b+t)/4\rceil,\ b\ge3t+8\); the \(2L-2\le E\le2L\) canonical band; the even cyclic \(a\) even, \(a/2\mid R\); or \(c/\gcd(c,R)\le3\). Otherwise §2 supplies the allocation and proof. In this low range there are 7,948 generated cycle witnesses, 11 locked pooled allocations and 5 locked allocations requiring local rank certification.

For the separately specified 97 triples, 5 use the previous small windows, 48 use locked pooled allocations, 42 are locked with some local tests and 2 require §3. No universal claim about \(t\ge21\) follows without an additional covering argument.

With Python 3.12 and NumPy run `python3 gap_cluster.py` and `python3 joint.py` beside `gap_data.json`, **without** optimization flags. Compare with `gap_cluster.log` and `joint.log`. The first program counts the two cases requiring the second as `joint.py`. A nonzero full actual tangent determinant has degree at most \(2abc\); coordinatewise interpolation on the official integer grid now gives the H3 witness as in the source reductions. These are mathematical and exact finite certificates, not a Lean or official acceptance claim.
