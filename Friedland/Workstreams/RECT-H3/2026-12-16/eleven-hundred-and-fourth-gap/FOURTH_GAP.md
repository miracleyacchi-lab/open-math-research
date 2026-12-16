# Every fourth gap: changing the owner word and rounding adjacent classes

**M+C.** With \(4\le a\le b<c<(a-1)(b-1),\ L=a+b-2,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R\), the \(R\) genuine affine tangent spaces generically span all \(abc\) dimensions whenever \(c=L+4\). Consequently the bounded integer-grid H3 witness exists for every fourth gap. This does not settle all larger gaps.

Use THIRD_GAP.md §§1–2 (genuine packets and residue-tree transportation), and its frozen small-axis, canonical, G49B, four-owner and actual quotient dependencies at e4a9da0519249347ba7059daf27d2121e06b2634 and the companion SECOND_GAP.md. We do not rely on the third-gap numerical result to deduce a fourth-gap result. Neither monotonicity across a change of rank nor an arbitrary independence of incoming derivative rows is assumed.

## 1. Exact weighted margins with three consecutive classes

Use cyclic counts \(M_i\) of sum \(R\), \(K_g=b-M_g,\ d_i=M_i-K_{i+1},\ e_g=c-M_g-M_{g-1}\), and \(X_g=K_ge_g-R+M_g+M_{g-1}\). Define
\[
 N_j=\sum_{i:d_i=j}M_i,\quad T=\sum_j jN_j,\quad
 \sigma=RL-cE=T-\sum_g X_g,\quad
 Z_g=X_g+\lfloor(g+1)\sigma/a\rfloor-\lfloor g\sigma/a\rfloor.
\]
Thus \(\sum Z_g=T\). The targets need label margins \(Q_{jg}\) of row sums \(N_j\) and weighted column sums \(\sum jQ_{jg}=Z_g\).

Suppose the positive classes are \(s-1,s,s+1\), \(s\ge2\), or only \(s,s+1\) with \(s\ge1\). Let \(B_{jg}=N_j Z_g/T\). Round \(B_{s-1,g}\) to integers with sum \(N_{s-1}\), taking the largest fractional parts upward. In the two-class case take this row to be zero. Put \(w_g=Z_g-(s-1)Q_{s-1,g}\). Round \(B_{s+1,g}\) down to the largest integer congruent to \(w_g\) modulo \(s\) not exceeding it. The deficit from the desired total \(N_{s+1}\) is a multiple of \(s\), since \(\sum w_g=sN_s+(s+1)N_{s+1}\), and lies in \([0,as)\). Add \(s\) in that many units, one per chosen position, using the largest discarded remainders first. Finally put
\[
 Q_{s,g}=(w_g-(s+1)Q_{s+1,g})/s.
\]
All desired equalities hold, and the absolute rounding errors in rows \(s-1,s+1,s\) are bounded by \(1,s,s+2\), respectively, the last by \(((s-1)+(s+1)s)/s\). Positivity and sufficient size are separate requirements. With these margins the hypotheses (1),(2) of THIRD_GAP §2 suffice; that lemma proves simultaneous realization through the genuine pure ladder and slot-load test.

## 2. Removing sparse classes at the fourth gap

For \(c=L+4\),
\[
 R=\lceil ab/2+ab/(a+b)\rceil .
\]
Assume \(a\ge25,\ b\ge\max(2000,10a)\), and put \(m=\lfloor b/2\rfloor\ge\max(1000,5a)\). If \(R=\lceil a(2b+4)/4\rceil\), apply the four-owner theorem. Otherwise \(20/11\le 2R/a-b<2\). A balanced word could leave just one class-one sender, unable to reach two targets; an odd demand there is not automatically dispensable. We change the owners before allocating labels.

Write \(k=\lfloor a/6\rfloor\).
* If \(b=2m\), put \(l=a(m+1)-R\), \(1\le l\le a/11\). Start from the constant \(m+1\) and put \(k+l\) entries at \(m\) and \(k\) at \(m+2\), with no two changed entries adjacent. Indeed \(4k+2l\le a\). The counts of classes \(1,2,3\) are \(2(k+l),a-4k-2l,2k\).
* If \(b=2m+1\), let \(h=R-a(m+1)\), \(9a/22\le h<a/2\). Use \(h\) highs \(m+2\), the rest lows \(m+1\), in exactly \(k\) runs of highs and \(k\) runs of lows. The respective class counts are \(a-h-k,2k,h-k\).

In both cases all three counts \(n_j\ge5a/33\), so each is at least four. All \(M_i\) lie between \(m\) and \(m+2\), \(m-2\le K_g\le m\) and \(a-1\le e_g=a+2-d_{g-1}\le a+1\). Since \(am\le R\le a(m+3/2)\), \(M_g+M_{g-1}=b+d_{g-1}\),
\[
 X_g\ge(m-2)(a-1)-a(m+3/2)+2m+1\ge3m/10,\qquad
 X_g\le 3m+4.
\]
Using \(\sigma<2a+2b\), we get \(3m/10\le Z_g\le16m/5\). Also
\((20/11)am\le T\le2a(m+2)\). Thus the rounded margins of §1 with \(s=2\) satisfy
\[
 \frac{5am}{33}\,\frac{3m/10}{2a(m+2)}-4
 \le Q_{jg}\le \frac{9n_j m}{5a}+4 .
\]
The lower bound exceeds 14. For each class, \(H=2j+1\le7\), the sender requirement in THIRD_GAP (1) is at most \(7(7+1)=56\), and \(\min e\ge7\). For the Hall inequality put \(n=n_j\). The available left side is at least \(n(m-54)\), and the right side is at most \(2(m+2)+2(9nm/(5a)+4)<n(m-54)\) by \(n\ge4,\ a\ge25,\ m\ge1000\). Finally the receiving slot load is bounded by
\[
 \sum_{j=1}^3 (j+1)\lceil Q_{jg}/e_g\rceil
 \le 2 Z_g/e_g+9\le(32/5)m/(a-1)+9\le m-2.
\]
This proves THIRD_GAP (1),(2), giving full tangent span in the entire analytic range.

For \(a\ge200\), \(E=\lfloor abL/(2a+2b)\rfloor\ge\lfloor a/4\rfloor L\) since \(b\ge a\). At failure of the canonical nonnegative test the canonical index \(u\ge\lfloor a/4\rfloor\) satisfies \(uL<E<(u+1)(L-u)\). Therefore \(L>u(u+1)>(a/4-1)a/4\ge11a\), so \(b\ge10a\ge2000\) as needed.

## 3. Exact remaining pairs

Use the archived first axes through eight. For \(9\le a<25\), the four-owner theorem applies to \(b>(4a-1)a\). At \(25\le a<200\), §2 applies for \(b\ge2000\) since \(10a\le1990\). For divisibility at a square first pair \(a=b\), no nonsquare premise of G49B is needed. Indeed \(R=a(a+1)/2\), so divisibility occurs exactly at odd \(a\); the uniform counts \(M=(a+1)/2\) give \(K=(a-1)/2,\ d=1,\ e=a+1,\ X=M\). Each donor sends one plain packet of size \(M\) to its target two steps ahead. The weight two fits, proving this branch directly. The remaining closed intervals, beginning at \(b=a\), give this exhaustive integer partition in fourth_gap.py:

| Test | Pairs |
|---|---:|
| Divisibility: G49B off the square, direct square as above | 15,235 |
| Direct four-owner | 10,719 |
| Canonical nonnegative including equality | 290,712 |
| Balanced word, exact §1 transport | 10,129 |
| Changed word, exact §1 transport | 20,652 |
| Verified plain packet tables | 1,221 |
| Joint quotient | 4 |
| Total | 348,672 |

The balanced counts are successive floor increments of \(R/a\). The changed word is given explicitly by the function tilt; where permitted, it uses the two word patterns of §2. The program checks the exact hypotheses on the actual counts and margins, not the large-parameter estimates. The packet branch additionally allows other values of \(k\). The generation of the tables is a search only: verify recomputes original margins using just the owner counts and list of packet entries, checking all donor budgets, forbidden edges, derivative deliveries and slot loads. It places the labels of each packet in distinct least-loaded slots as in SECOND_GAP §1. The hash covers 447,001 generated packets and their owner records.

For the remaining four cases use the same joint ordinary quotient and normalized derivative matrix as in FIRST_GAP §5, including actual lifts of overflow relations, on the balanced word with seed 7 and prime 1009. The full chart tests and exact leading square in fourth_gap_residual.py give:

| \((a,b)\) | ordinary base | joint size | rank |
|---|---:|---:|---:|
| (12,36) | 2250 | \(339\times339\) | 339 |
| (15,19) | 1953 | \(182\times174\) | 174 |
| (17,27) | 3586 | \(312\times306\) | 306 |
| (19,23) | 3879 | \(268\times260\) | 260 |

All inner products have lengths below 400, and the same \(400^2\,1009^3<2^{63}\) bound, invertible-chart check, rational lift and reversal of genuine row limits as in THIRD_GAP §4 apply. Thus a full integer tangent minor is nonzero as a polynomial. Its degree at most \(2abc\) yields the official grid witness by interpolation.

Run python3 fourth_gap.py and python3 fourth_gap_residual.py with assertions enabled and NumPy available for the latter. Compare the .log files; the four matrix digests use unsigned little-endian 16-bit entries in row-major order. The finite table proves only the indicated bounded complement. The analytic statement does not follow from extrapolating its counts.

Frozen geometric dependencies: THIRD_GAP §§1–2 at `141001c10a68f0a6627a01fb447b7a6a893048dd` and SECOND_GAP §1 at `6ca201c9358e479bda99f089e3dc1501e9db60e8`.
