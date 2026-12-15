# Short third axis: genuine exact-rate descent and the 17a cutoff

**M using an arithmetic start and the pinned small-width H3 theorem.** Let \(a\ge1018\). In all strict short-third formats \(a\le b<c<a+b-2\), full critical tangent rank holds for **every** admissible width. Sections 1–3 establish \(b\ge17a\); §4 covers the remaining widths. It holds more precisely whenever an independent start for the target residue lies in the scopes below. There is no condition on the short gap, parity or actual obstruction rank.

## 1. Old slice and flattening bounds

Use \(\delta=a+b-c-2\), \(x=b+c\), and \(r_0=[a(x-a+2)+J]/4\) with positive integral \(J\). For any \(a\)-flattener rank \(j_0\) of a nonzero old conormal, specialize its old first marks to distinct points on the degree \(a-1\) rational normal curve for this exclusion argument only. A normal rank-\(s\) minor of the resulting polynomial matrix has degree at most \(s(a-1)\) and hence the total rank loss at these marks is at most \(s(a-1)\), counting each rank loss as a lower bound on the order of vanishing of the minor. The literal second and third tangent arms then impose at least \(2s(r_0-a+1)\) conditions on their free old factors. The projective parameter count for such conormals is at most \(j_0(a-j_0)+j_0s(x-s)-1\): choose the first covector support; from one fixed first-axis basis of curve samples choose a sublist spanning its dual, then its matrix evaluations there determine the tensor. Thus for \(j_0\le\alpha a\) the cost divided by \(s\) is greater than \(a(x-a)/2-a+2\) and the parameters divided by \(s\) are at most \(\alpha a(x+(1-\alpha)a-1)\). A positive difference excludes these ranks on the curve and, by projectivity of the excluded incidence, on a generic open of all old data. Separately, every nonzero matrix slice \(T(v,-,-)\) annihilates the old second-third radial pairs, so its ordinary rank exceeds \(\lfloor\chi a\rfloor\) whenever \(m(x-m)-1<r_0\) for \(m\le\chi a\).

The following three choices make both inequalities strict at \(a\ge1018\) (and increasingly so with \(x\)):
\[
\begin{array}{c|c|c|c|c}
\text{tier}&x_{\min}&\alpha&\chi&\pi\\ \hline
0&2a+1&.1768&1/8&1/16\\
1&4.8a+1&.345&.2&.1\\
2&6a-1&3/8&.216&.108
\end{array}
\]
For the flattening inequality the differences at the three endpoints are respectively
\[
 (1341/1562500)a^2-a/2+2,\quad (1.9-.345\cdot5.455)a^2-a/2+2,\quad a^2/64-.75a+2.
\]
For ordinary rank, compare \(m(x-m)\) at \(m=\chi a\) (its increasing upper bound) against \(a(x-a+2)/4\); for the tight last row the difference is \(.000656a^2+.466a\), and in tiers 0 and 1 the respective margins are at least \(a^2/64+5a/8\) and \(.03a^2+.55a\). Set \(K=\lfloor\alpha a\rfloor+1\), \(p=\lfloor\pi a\rfloor\), \(g=K-p\), \(t=a-g\). The capacity is \(C_i=(p+1)g\). These choices have \(2p\le\lfloor\chi a\rfloor\). We have \(K>p,\ t\ge3,\ g\le t-2\).

## 2. Fixed-plane mixed Schur improvement and literal readouts

Fix a first-axis plane \(P_0\) of dimension \(t\). On any prescribed surviving old conormal space \(W\), consider \(T\mapsto T(-,y,z)|_{P_0}\) of generic rank \(h\). At a maximal-rank pair pivot a constant rank-\(h\) block. In the Schur complement, the mixed coefficient of the two old-factor displacements says that for every \(v\) in the left kernel and \(T\) in the right kernel, \(T(v,Y,Z)\) is the sum of two products of length \(h\), hence a matrix of rank at most \(2h\). The detailed coefficient identity is in MIXED_SCHUR.md. For \(h<p\) it vanishes by the old radial ideal rank bound above. If \(\dim W>h\), a nonzero right-kernel tensor would then vanish on the entire \(t-h\) dimensional left kernel, so have first-flattening rank at most \(g+h<K\), impossible. This proves radial rank at least \(\min(\dim W,p)\) on the *same* active plane, for every \(W\); for the full first space the same proof gives rank at least \(\min(\dim W,p+1)\) because \(2p\le\lfloor\chi a\rfloor\) and \(p<K\).

Use the pinned literal shared-owner \(t\)-pure, \(g\)-shared chart. If \(J\le g\) or \(\nu\le g<J\) its earlier estimate already suffices. Otherwise choose \(g\) shared old pairs consecutively. For each probed pair impose up to \(p\) active scalar readouts on the surviving old space before imposing its own diagonal scalar; the preceding lemma supplies their independence and the additional independent diagonal scalar. A generic shared first vector can be chosen outside the span of \(P_0\) and previous shared first vectors while imposing that scalar: avoidance of the first span and nonmembership of the evaluation in the previous scalar span are intersecting nonempty open conditions. Stop at \(s_{\rm add}=\min(\nu-g,pg)\) active conditions with a partial last mark if needed, reserving one independent scalar for each of all \(g\) shared marks. Thus the active conditions have rank \(s_{\rm add}\) on the remaining \(E_g\), which has dimension \(\nu-g\).

Give each shared pair a separate pure tilt mode \(u_i^q\) with \(2\le q\le g+1\le t-1\). The classes of these sequences are independent modulo affine sequences. The actual active-row divided-difference test for the mode of shared mark \(s\) is, by its shared first arm, \(-T_{0,j}(y_s,z_s)/(u_s-u_j)\) in every active row \(j\); rescale by the nonzero denominator and take the desired decoding linear combinations within \(P_0\). No active groups, Cauchy limiting nodes or unproved independence of repeated projections are needed. The leading tilt kills \(T_0=0\) by the exact shared \(F(y_s)+G(z_s)=0\) equations in that sector. On the image \(H\subset E_g\) of the actual base restriction its rank \(\ell\) obeys \(\operatorname{codim}_{E_g}H+\ell\ge s_{\rm add}\).

As in the pinned two-scale literal-derivative argument, general free second tilts are applied modulo the leading image of dimension \(\ell\). The projected homogeneous pair stratum has projective dimension at most \(-J+g-1+\ell\); single-sector strata satisfy the same bound provided \(J\le a\delta/2\): the parabola gap is at least \(a\delta/4+J/2\). To check the latter when \(c<2a-2\), maximize at the vertex of \(m(c+2-m)\); the difference without \(J/2\) is at least \(ab-a\delta/2-(b+a-\delta)^2/4\), increasing up to \(b=a+\delta\) and bounded below there by its value at \(b=a\), \(\delta(2a-\delta)/4\). When \(c\ge2a-2\), maximize over \(m\le a\) at \(m=a\) to get the stronger \(a\delta/2+J/2\). These are actual old/shared/tilt incidences. The residual vector dimension is at most
\[
 \dim H-\ell+\max(0,\ell-J+g)\le\max(0,\nu-J)
 \qquad (J\le C_i).
\]
Indeed \(\operatorname{codim}_{E_g}(H)+\ell\ge s_{\rm add}\). The leading-scale and actual perturbation minor lifts therefore give exact-rate descent of \(\min(\nu,J)\) at budget \(r_0+a\) and dimensions \((a,b+2,c+2)\).

## 3. Choose the start by the target residue

Fix target \(b\ge17a\). Put \(D=a+(c-b)-2\), \(P_{\rm ar}=aD\delta\), \(S=2b+D\), and \(J=4R-a(b+c-a+2)\); the fixed-residue signed expected deficit at width \(B\) is \((P_{\rm ar}-J(2B+D))/4\). At our target
\[
 0<J<P_{\rm ar}/S+4<a\delta/18+4\le a\delta/2.
\]
This limits the *fixed* \(J\), also at all earlier lifting steps. The following cases provide an independent start, or an already full earlier budget in tier 0:
- If \(J\le C_0\), use SEED_BRIDGE.md with the pinned \(b\le3a\) rank. This handles every parity; the only new finite computations are exact integer start inequalities.
- If \(C_0<J\le C_1\), then \(\delta>.128a\) since \(C_0\ge .00714375a^2\) and \(J<a\delta/18+4\). Let \(B_*=2.4a\) rounded up to the correct width parity. Then \(S_*<6.8a\), and \(P_{\rm ar}\ge .239616a^3-.512a^2\) by concavity of \(\delta(2a-4-\delta)\). Also \(P_{\rm ar}-J S_*>.8P_{\rm ar}-27.2a>4(6.8a)^2\), using \(S\ge 34a\). At \(B_*\le3a\), the number of labels deleted from full critical rank to get the track's budget is at least \(S_*\), greater than the critical slack. Exact concavity deletion proves independence. Every later old width has \(x\ge4.8a+1\).
- If \(J>C_1\), then \(\delta>a/3\), since \(C_1\ge .0245a^2\). Use the greatest same-parity \(B_*\le3a\), so \(S_*<8a\) and all subsequent widths have \(x\ge6a-1\). The estimates \(P_{\rm ar}\ge5a^3/9-4a^2/3\) and \(P_{\rm ar}-J S_*>(13/17)P_{\rm ar}-32a>256a^2\ge4S_*^2\) again give exact independent deletion at this archived format. The capacity is adequate: \(C_2\ge.028836a^2\) and \((35a-1)(C_2-3)>a(a-2)^2\) for \(a\ge1018\). Since \(S\ge35a-1\), the critical residue bound \(J<P_{\rm ar}/S+4\) gives \(J\le C_2\).

At an independent start the actual corank is the signed expected deficit, and each two-width step decreases the latter by \(J\). The proved exact-rate descent and the trivial row-count lower bound match until the positive part is zero. A full earlier budget, when used, remains full by the same descent. At the critical target the positive part is zero. The original nonzero full-size determinant of the actual tangent map has degree at most \(2abc\), hence yields the official bounded integer grid by univariate interpolation separately in each coordinate.

This leaves moderate widths below the stated threshold outside the prior results, dimensions \(a<1018\) outside previous proofs, and other long-third bands. No complete H3 claim.


**All widths in the first 29 gaps below \(c=L\).** At \(a\ge1018\), \(1\le\delta=L-c\le29\), the archived \(b\le3a\) band covers the initial widths. For \(b>3a\), \(D/S<1/4\), so \(J<29a/4+4\le .00714375a^2\le C_0\) at all such \(a\). The same uncapped residue seed and tier 0 exact-rate lift applies. Unlike a purported argument that all critical jumps are \(+a\) or \(+a-1\), neither this result nor the 17a cutoff assumes that larger drops cannot occur.


## 4. All remaining short-third widths at a≥1018

For \(b\le17a\) and \(c<L\), the critical complement satisfies \(E=\lfloor abL/(L+c)\rfloor\ge \lfloor a/4\rfloor L\), since \(ab/(L+c)>ab/[2(a+b)]\ge a/4\). Let \(s\) be the canonical index with \(f(s)\le E<f(s+1)\), or the last index \(a-1\) at equality. As \(R\ge b\), \(E\le f(a-1)\). Since \(f(\lfloor a/4\rfloor)\le\lfloor a/4\rfloor L\), the canonical \(s\) is at least \(\lfloor a/4\rfloor\). For these \(a\), \(s(s+1)\ge a^2/16-a/4>18a>L\). Thus the strict negative interval \(sL<E<f(s+1)=(s+1)(L-s)\) is impossible, because it would give \(L>s(s+1)\). Equality or canonical positive therefore applies and is already proved in the pinned archive. This joins the new \(b\ge17a\) theorem with no assumption that the critical jumps have size \(a\) or \(a-1\). Together, all short-third formats at \(a\ge1018\) are covered.
