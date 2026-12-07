# Exact odd-axis parity seeds and a uniform square-root bound

2026-12-07 JST. All arguments in Sections 1–5 are exact integer arguments for arbitrary odd a>=7. The tangent-span consequence uses the previously proved actual width-two border theorem. The verification script performs arithmetic only; no tensor rank is inferred from a bounded scan.

## 1. Statement

Fix an odd integer a>=7. Write

\[
b=a-2,\quad C=ab^2,\quad
R_a(m)=\left\lceil\frac{am^2}{2m+b}\right\rceil
\quad(m\ge a).
\]

Define

\[
\mathcal A(a)=\{a,a+1\}\cup
\{m\ge a+2:R_a(m)<R_a(m-2)+a\}.
\tag{1}
\]

Then the following hold.

1. The exact first stable width in each parity is
   \[
   M_{\rm odd}=\frac{C-b}{2},\qquad
   M_{\rm even}=2\left\lceil\frac{C-3b}{12}\right\rceil.
   \tag{2}
   \]
   The last member of each parity of A(a) is exactly the corresponding M. In particular A(a) is finite and lies in [a,M_odd].
2. The plateau-jump algorithm in Section 3 enumerates A(a) exactly using only integer arithmetic. It does not visit every width before M_odd.
3. Its total number of seeds satisfies the uniform bound
   \[
   \boxed{|\mathcal A(a)|\le
   \left\lceil\sqrt{a(a-2)^2}\right\rceil+2
   =\left\lceil(a-2)\sqrt a\right\rceil+2.}
   \tag{3}
   \]
   Thus the seed count is O(a^(3/2)), although the largest seed is O(a^3).
4. If the literal tangent map has full span at R_a(m) for every m in A(a), then it has full span at R_a(m) for every integer m>=a. This is conditional on actual certificates for all the seeds of the chosen a. It is not a proof that all odd first dimensions are solved.

The seed set is minimal for the propagation mechanism consisting solely of the exact expected-count width-two edges in Section 5. It is not claimed minimal among all possible mathematical constructions or additional growth theorems.

## 2. Exact correction and stable thresholds

Put n=2m+b and

\[
\eta_m=\begin{cases}1&m\text{ even},\\3&m\text{ odd}.\end{cases}
\qquad
Q_a(m)=\left\lceil\frac{C+\eta_m n}{4n}\right\rceil.
\tag{4}
\]

Polynomial division gives

\[
\frac{am^2}{2m+b}
=\frac{2am-ab}{4}+\frac{C}{4n}.
\]

Since ab=a(a-2) is 3 modulo 4, the integer 2am-ab has residue eta_m modulo 4. Hence

\[
\boxed{R_a(m)=\left\lfloor\frac{2am-ab}{4}\right\rfloor+Q_a(m).}
\tag{5}
\]

At fixed width parity, increasing m by two increases the floor term by a, increases n by four, and cannot increase Q. Therefore

\[
R_a(m)-R_a(m-2)
=a+Q_a(m)-Q_a(m-2)\le a.
\tag{6}
\]

Consequently (1) is exactly the list of the two initial widths together with the strict drops of Q in either parity.

The correction Q is a positive integer. It equals one exactly when

\[
C\le(4-\eta_m)(2m+b).
\tag{7}
\]

For odd m, eta=3, so (7) is 2m+b>=C. Because C=ab^2 is congruent to a modulo 4 and b=a-2, the integer (C-b)/2 is odd. It is therefore exactly the first odd width satisfying (7).

For even m=2t, eta=1, and (7) is C<=3(4t+b), equivalently t>=ceil((C-3b)/12). This gives the even formula in (2).

These thresholds are beyond the initial widths for a>=7. Indeed

\[
C-3b-6(a+1)=a(a-5)(a+1)>0,
\]

so M_even>a+1. Also

\[
M_{\rm even}<\frac{C-3b}{6}+2,
\quad
M_{\rm odd}-\left(\frac{C-3b}{6}+2\right)=\frac C3-2>0.
\]

Thus M_odd>M_even. Immediately before either threshold in its own parity, Q>=2, while at the threshold Q=1. Each threshold is itself a strict-drop seed. Afterwards Q remains one forever, proving the exact final-anchor and termination assertions.

## 3. Exact quotient plateau jumps

Fix one parity and its eta in {1,3}. For any correction value k>=2,

\[
Q_a(m)=k
\iff
4(k-1)-\eta<\frac Cn\le4k-\eta.
\]

Both relevant denominators are positive. The exact interval of positive integer denominators is therefore

\[
\boxed{
\left\lceil\frac C{4k-\eta}\right\rceil
\le n\le
\left\lfloor\frac{C-1}{4(k-1)-\eta}\right\rfloor.}
\tag{8}
\]

Only n in the fixed congruence class 2m+b modulo 4 occur in this parity. Suppose its current seed is m, with denominator n and correction k>=2. Set

\[
E=\left\lfloor\frac{C-1}{4(k-1)-\eta}\right\rfloor,
\quad E'=E-((E-n)\bmod4),
\]

where the remainder lies in {0,1,2,3}. Then E' is the last eligible denominator on the current plateau, and the next seed is

\[
\boxed{m'=\frac{E'+4-b}{2}.}
\tag{9}
\]

All widths between m and m' in this parity have the same correction, while the correction at m' is strictly smaller. Some correction values may be skipped, and the algorithm correctly skips them. Start at m=a in the odd parity and m=a+1 in the even parity. Stop as soon as k=1. Equations (7)–(9) prove that this returns exactly A(a), not a larger sufficient list.

## 4. Proof of the O(a^(3/2)) bound

Let L=ceil(sqrt(C)), so C<=L^2.

First count anchors whose denominator n is at most L. Across the two width parities, every denominator is odd and no denominator is repeated. Hence there are at most ceil(L/2) such anchors.

For n>L, one has C/n<L. At an even-width anchor,

\[
1\le Q_a(m)\le\left\lceil\frac{L+1}{4}\right\rceil;
\]

at an odd-width anchor,

\[
1\le Q_a(m)\le\left\lceil\frac{L+3}{4}\right\rceil.
\]

Within either parity, the correction values at distinct anchors strictly decrease. Thus each possible correction value contributes at most one anchor in that parity. Summing gives

\[
|\mathcal A(a)|\le
\left\lceil\frac L2\right\rceil+
\left\lceil\frac{L+1}{4}\right\rceil+
\left\lceil\frac{L+3}{4}\right\rceil=L+2.
\]

The last identity follows immediately in the four residue classes of L modulo 4. This proves (3) for every odd a>=7, without using any scan or a fixed bound on a.

## 5. Exact tangent-span reduction

Use the previously proved actual width-two border statement for odd a>=7:

\[
r\ge\left\lceil\frac{a(2m-a+2)}4\right\rceil
\quad\Longrightarrow\quad
\operatorname{Border}(a,m,2,r,a).
\tag{10}
\]

At r=R_a(m), its budget always holds, because

\[
\frac{am^2}{2m+a-2}
-\frac{a(2m-a+2)}4
=\frac{a(a-2)^2}{4(2m+a-2)}>0.
\tag{11}
\]

An old-span minor and a border minor are nonzero polynomials on the same irreducible actual-factor space, so their opens intersect. Solving the border and then correcting the old block gives

\[
\operatorname{Spans}(a,m,m,R_a(m))
\Longrightarrow
\operatorname{Spans}(a,m+2,m+2,R_a(m)+a).
\tag{12}
\]

At a nonseed target m+2, equation (6) gives R_a(m+2)=R_a(m)+a. Thus (12) proves exactly the required next expected rank. Induction in each parity proves every width from the finite seed list.

Conversely a seed has no incoming equality edge from the preceding width in its parity. It cannot be reached from smaller widths using only those edges. This proves the asserted minimality within this precisely stated propagation mechanism.

The original bounded factors also follow whenever full span has been proved: a maximal minor of the actual polynomial Jacobian has total degree at most 2am^2. The product-grid root bound gives a nonzero specialization with all fixed factor coordinates in {0,...,2am^2}. This is the exact `Fin(2am^2+1)` witness, with the fixed factors chosen before the arbitrary target tensor.

The source for (10) is the prior universal-border paper proof, Git blob `8a13ad2749218954d25d2368d71983664490c57e`; its independently audited local copy is `/workspace/scratch/9c352440dddf/odd_cont_20261207/literature/dependencies/UNIVERSAL_WIDTH_TWO_BORDER.md`. The arithmetic in this note does not newly formalize that geometric theorem.

## 6. Width-one transfers: safe criterion and its limits

For a=2s+1 and u=floor(s/2), the previously audited width-one construction gives

\[
r\ge s(m-u)\quad\Longrightarrow\quad
\operatorname{Spans}(a,m,m,r)\Longrightarrow
\operatorname{Spans}(a,m+1,m+1,r+s+1).
\tag{13}
\]

Its border proof is elementary: take s+1 extra first factors to be coordinate vectors, each with both new long coordinates one. Their long arms kill the corresponding s+1 slices of the border conormal. One zero-tail extra point kills the corner of every remaining slice. The other s extra points allocate u old Z coordinate tails and s-u old Y coordinate tails, killing those old covector entries. There remain s first-factor slices, each with m-u P entries and no more than m-u Q entries. Exactly s(m-u) old coordinate points kill all of them by their two new-coordinate arms. Common-open gluing proves (13).

A target t>a may therefore be omitted from the seed list if both numerical conditions hold:

\[
R_a(t-1)\ge s(t-1-u),\qquad
R_a(t)=R_a(t-1)+s+1.
\tag{14}
\]

No omission follows from the budget alone. With m=t-1, n=2m+a-2, r=R_a(m), and sigma=rn-am^2, the exact next-count gate is equivalently

\[
0\le\sigma+2(r-sm)+sa<n+2.
\tag{15}
\]

Indeed the middle expression equals (r+s+1)(n+2)-a(m+1)^2.

If a finite collection of seeds satisfies (14), deleting those seeds is safe by induction on the width: their immediate predecessors have already been handled. The current exact checker finds no such deletions from A(a) for odd a=7,9,...,101. Accordingly this note claims no improved seed list from width-one growth. In particular one must not replace the exact gate by the assertion that a width-one bridge always reaches the next expected rank.

## 7. Examples and executed verification

| a | M_even | M_odd | Seed count |
|---:|---:|---:|---:|
| 7 | 28 | 85 | 7 |
| 9 | 70 | 217 | 11 |
| 11 | 144 | 441 | 15 |
| 13 | 258 | 781 | 23 |
| 15 | 416 | 1261 | 31 |

The exact lists needed for the current continuation are

\[
\begin{aligned}
\mathcal A(11)=\{&11,12,15,16,17,20,23,26,31,36,45,60,85,144,441\},\\
\mathcal A(13)=\{&13,14,15,16,17,18,19,20,23,24,27,30,33,36,41,48,\\
&55,66,83,108,153,258,781\}.
\end{aligned}
\]

`python verify.py` checks equations (5)–(9), both stable thresholds, width-two drops, the width-one slack identity, and equality of direct and jump-generated seed lists for all odd a=7,...,101 and every integer width from a through M_odd+2: 6,411,680 formats. It also checks complete jump lists and endpoints at a=103,151,201,301,501,1001. The last has 30,107 seeds, below the proved bound 31,609. No dense or compressed tensor rank is computed by this script.

The arbitrary-a conclusions are the written proofs above. The finite arithmetic run is a check of the formulas and implementation, and does not certify tangent span at any seed. In particular infinitely many odd first dimensions still require a uniform geometric proof or a mathematically justified reduction in a.
