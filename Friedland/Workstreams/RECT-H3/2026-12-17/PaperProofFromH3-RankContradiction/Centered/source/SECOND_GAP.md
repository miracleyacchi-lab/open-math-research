# The second gap: pure ladders and parity transport

**M+C.** For all \(4\le a\le b<c<(a-1)(b-1)\), put \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\), \(E=ab-R\), \(\sigma=RL-cE\). If \(c=L+2\), the \(R\) actual affine tangent spaces at general rank-one tensors span the whole space of dimension \(abc\). The bounded integer-grid witness follows. This theorem does not assert a conclusion for all gaps \(c-L>2\); the packet rule in §1 does apply at arbitrary gaps.

Use FIRST_GAP.md §1 for the actual normalized rows and overflow directions. Relative to Friedland/Workstreams/RECT-H3 at fa9748e9cd109c7e2942b9d2a759668dc3ea99a8, use the complete axes through eight (2026-12-16/seven-eight-closure/PROOF.md and its small-axis predecessors), 2026-12-15/all-canonical-positive-budgets/PROOF.md with the equality inputs, 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §2 (G49B), and 2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md.

## 1. A pure ladder and the slot-load receiver rule

Use positive cyclic owner counts \(M_i<b\) summing to \(R\), full destination \(i+1\), and
\[
 K_g=b-M_g,\quad d_i=M_i-K_{i+1}\ge0,\quad
 e_g=c-M_g-M_{g-1}>0,\quad N_g=R-M_g-M_{g-1},\quad X_g=K_ge_g-N_g .
\]
The normalized ordinary and derivative rows are those of FIRST_GAP §1, with \(W_i=\ker(P_{i+1}Y_i)\) of dimension \(d_i\). Distinct packets at a donor use disjoint labels and go to targets \(g\ne i,i+1\). A source with \(d_i=0\) need not send anything. Unused labels are allowed.

At **any** \(d=d_i\ge1\), let a plain packet use \(p\ge d+1\) labels. Separate packet centers as in FIRST_GAP: use \(s_j=\lambda+\eta u_j\) and \(v_{jg}=\eta\zeta V_j\) with other partial velocities zero. Use zero velocities on waste with separate slopes. Take \(\eta\to0\) first, then retain these plain kernel rows after dividing by \(\zeta\) while taking \(\zeta\to0\). In a final limit use within the packet
\[
       u_j=\tau^{p-j},\qquad V_j=\tau^j,\qquad j=1,\ldots,p .
\]
Indeed for \(j\ne h\) the divided difference at evaluation \(h\) is exactly
\((V_j-V_h)/(u_j-u_h)=-\tau^{j+h-p}\).
Generically the restriction of \(W_i\) to any \(d\) coordinates is an isomorphism, since every complementary \(K_{i+1}\)-minor of \(P_{i+1}Y_i\) is nonzero on a common open. For this evaluation take the \(d\) smallest indices \(j\ne h\) and choose the basis of \(W_i\) giving the coordinate basis there. Divide each resulting row by its indicated signed power of \(\tau\); all remaining terms have larger index and disappear. The genuine evaluation supplies all \(d\) separate products
\[
                 P_g y_{ij}\otimes Q_g z_{ih}
\]
for the selected indices. Including its ordinary row (index \(h\)), its **weight** is \(d+1\). The packet delivers \(dp\) derivatives. This is a degeneration after the full and partial pivots; no assertion that a formal count of independent derivative directions suffices has been used.

One can also use filled packets when \(d=1\), with exactly the color rule of FIRST_GAP §1. A color of size \(r\) gives weight \(p-r+1\) per label of that color, and the cost \(w=p(p-1)-\sum r^2\) is charged against \([-X_{i+1}]_+\) in total at that donor. Such a packet delivers \(p+w\) derivatives. In retaining mixed plain and filled packets, the extra \(\zeta\) is applied only to plain velocities so the proof of coefficient surjectivity for the filled packets is unchanged.

**Slot-load test.** At \(g\) put every incoming packet's \(p\) evaluation labels in distinct slots among \(e_g\), allowing slots to be shared across packets. Require that the total weight in each slot be at most \(K_g\) and the derivative delivery be at least \(X_g\). These conditions suffice for full rank. For this target alone specialize each assigned \(Q_g z_{ih}\) to its slot coordinate. In a slot the products have distinct middle labels: within one packet just one evaluation occupies it, and different packets use disjoint middle labels. Thus each slot's projected columns are independent on a full-spark open. Other exterior ordinary labels are free to complete the resulting rank until saturation. This proves a nonzero receiver minor in the unconstrained data. The receiver opens intersect the coefficient, full-pivot and overflow opens as in FIRST_GAP §1, so this uses a common genuine realization. In particular, the sum of all incoming packet sizes need not be bounded by \(K_g\).

## 2. Parity transport when \(d_i\in\{0,1\}\)

Let \(D\) be the number of senders (those with \(d_i=1\)), \(S\) their list of label counts. Here and only here write \(\min S,\max S\) for its extreme entries. Direct summation gives \(\sum S-\sum X=\sigma\). Suppose
\[
\begin{aligned}
&a\ge8,\qquad D\ge4,\qquad D\le a\le2D,\qquad
 \min e\ge3,\quad \min X\ge6,\quad \min S-\lceil\sigma/D\rceil\ge9,\\
&\sum X-3(D+a-1)\ \ge\
 \max\{\max S+2\max X,\ 2\max S+\max X\},\\
&2\lceil X_g/e_g\rceil\le K_g\qquad\text{for all }g.
\end{aligned}                                                    \tag{1}
\]
Then plain pairs and triples suffice.

Discard \(\sigma\) sender labels as evenly as possible, leaving row totals at least 9 and equal aggregate row and column totals. In the bipartite graph from senders to targets only own and successor are forbidden; a target therefore misses at most two senders. Place senders in any cyclic order. Match every consecutive pair of senders to a distinct common target by Hall: a pair sees at least \(a-4\) targets, and any set of more than \(a-4\ge4\) pairs sees all targets since a target can be missed by at most four pairs. The resulting edges form an alternating cycle. Attach the remaining \(a-D\le D\) targets as leaves to distinct allowed senders: each sees at least \(D-2\), and any three see all. Remove one cycle edge. This gives a spanning tree with sender degrees at most three and target degrees at most two.

Along the tree eliminate leaves. If a current leaf margin is odd place one triple on its edge, subtracting 3 at both ends; remove this leaf from the parity calculation. The displayed margin bounds prevent any negative value even at full degree. The last vertex is even by the equal initial totals. Divide the remaining even margins by two. An integral transportation now exists in the original allowed graph: a single sender misses at most two columns, two distinct senders have at most one common forbidden column, and any three see all columns. The total before division is at least \(\sum X-3(D+a-1)\), so (1) gives every required Hall inequality. This is ordinary integral matching of unit copies. Place one plain pair per matched unit. At a receiver assign the resulting \(X_g\) labels consecutively modulo \(e_g\), keeping each packet together. Each packet uses distinct slots and the largest slot load is at most \(2\lceil X_g/e_g\rceil\). Section 1 proves the claim.

## 3. Infinite part at \(c=L+2\)

Here \(c=a+b\). Write
\[
 m=\lfloor b/2\rfloor,\qquad
 R=\left\lceil ab/2+ab/(2(a+b-1))\right\rceil,\qquad h=R-am .
\]
Assume \(a\ge116\) and that none of the divisible-\(a\), direct four-owner or canonical nonnegative tests applies. Since
\[
 E=\left\lfloor abL/(2L+2)\right\rfloor,\qquad
 \frac{ab}{2L+2}-\frac a4
 =\frac{a(b-a+1)}{4(a+b-1)}>\frac1L ,
\]
we have \(E/L>a/4\). The increasing canonical index \(s\) with \(s(L-s+1)\le E<(s+1)(L-s)\) satisfies \(s\ge\lfloor a/4\rfloor\). As \(sL<E\), we obtain \(L>s(s+1)>(a/4-1)a/4\ge7a\). Thus \(b\ge6a\), \(m\ge3a\).

Use \(M_i=\lfloor(i+1)R/a\rfloor-\lfloor iR/a\rfloor\), with \(h\) high entries \(m+1\), the rest low \(m\). Two adjacent counts sum to either the floor or ceiling of \(2R/a\).

* Even \(b\): \(3a/7\le h\le a/2\); the upper bound uses failure of the direct test \(R=\lceil a(2b+2)/4\rceil,\ b\ge14\). High entries are isolated. Then \(d_i\in\{0,1\}\) and \(D=2h\). The demand at a low after a low, a high after a low, and a low after a high respectively is \(2m-h,\ m-a-h+2,\ m-h+1\).
* Odd \(b\): \(13a/14\le h\le a-1\), the upper bound by nondivisibility. Low entries are isolated. Then \(d_i\in\{0,1\}\) and \(D=2h-a\). Demands at a low after a high, a high after a low, and a high after a high respectively are \(2m+a-h+1,\ 2m-h+1,\ m-h+2\).

In both cases \(D\ge6a/7\), \(e_g\ge a-1\), \(K_g\ge m-1\), and \(m/2\le X_g\le3m\). Each sender has at least \(m\) labels and at most \(m+1\). We have
\(\lceil\sigma/D\rceil\le1+(4m+2a)7/(6a)\le m/10\).
The total in (1) is at least \((a/2-2)m>8m\), whereas its required bound is at most \(8m\). Finally \(2\lceil X_g/e_g\rceil\le6m/(a-1)+2\le m-1\). Thus (1) holds, with no extra condition on the slack or parity.

## 4. Exact remaining proof

First axes through eight are already covered. For \(9\le a<116\), the four-owner theorem covers \(2b>(2a-1)(2a-2)\). The closed remainder \(a\le b\le\lfloor(2a-1)(2a-2)/2\rfloor\) is verified by second_gap.py using integers:

| Test | Pairs |
|---|---:|
| G49B | 380,064 |
| Canonical nonnegative, including equality | 255,332 |
| Direct four-owner | 315,796 |
| Parity transport, (1) | 49,118 |
| Locked packet tables | 139 |
| Joint residual | 1 |
| Total | 1,000,450 |

For a locked pair, second_gap_packets.json gives entries [sender, receiver, size, cost, multiplicity] using zero-based cyclic indices in the balanced floor order. The program verifies allowed pairs, costs via the color partitions, available labels, overflow charges and derivative demands. To check §1's slot assignment it processes packet weight lists in descending lexicographic order, assigning each packet's descending weights to distinct slots of least current load, then sorting loads again. No optimization solver or heuristic success assumption is used. The locked and joint input sets are checked for exact equality with those selected in the stated finite remainder.

The one exceptional triple \((11,17,28)\) has \(R=97\). Use the joint quotient of FIRST_GAP §5, exactly the same leading charts, seed 7 and prime 1009, in second_gap_residual.py. The ordinary base has rank 873, the residual matrix is \(63\times61\), and the leading square is invertible, so the rank is 61. This example needs only kernel rows, not ordinary overflow. The same 64-bit bounds apply (all dimensions of inner products are below 400), and every required earlier chart is checked invertible. Its full modular minor therefore lifts to characteristic zero.

Run python3 second_gap.py and python3 second_gap_residual.py (NumPy, assertions enabled) and compare the respective .log files. The latter includes SHA-256 of the entire joint matrix as unsigned little-endian 16-bit entries in row-major order. The actual-row degenerations and lifting yield a genuine nonzero integer tangent minor of degree at most \(2abc\), hence the standard bounded integer grid by coordinatewise interpolation. The C steps above are exact bounded certificates, not extrapolations.

For the frozen dependency on FIRST_GAP.md, use commit `86a6ee8426471beec4089b22aa4eda229bd8e4aa`, path `Friedland/Workstreams/RECT-H3/2026-12-16/first-gap-and-widthfree-third/FIRST_GAP.md`.
