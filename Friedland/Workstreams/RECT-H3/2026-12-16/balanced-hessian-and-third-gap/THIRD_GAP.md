# Every third gap, and a residue-tree lemma for arbitrary derivative classes

**M+C.** Let \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\), \(E=ab-R\). At **every** \(c=L+3\) the \(R\) genuine affine tangent spaces span the \(abc\)-dimensional space for general rank-one points. The usual bounded integer-grid witness follows. This is an all-width third-gap proof, not a claim for all larger gaps.

Use the actual full-pivot quotient and overflow of FIRST_GAP.md §§1,5 and the pure ladder and slot-load rule of SECOND_GAP.md §1. The frozen dependencies, relative to Friedland/Workstreams/RECT-H3 at e4a9da0519249347ba7059daf27d2121e06b2634, are 2026-12-16/first-gap-and-widthfree-third/FIRST_GAP.md, 2026-12-16/seven-eight-closure/PROOF.md and its predecessors through first axis eight, 2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md (four-owner), 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §2 (G49B), 2026-12-15/all-canonical-positive-budgets/PROOF.md with the equality inputs. SECOND_GAP.md is the companion second-gap proof; we only need its first section.

## 1. Genuine packet extension

Use cyclic counts \(0<M_i<b\) summing to \(R\). Set
\[
 K_g=b-M_g,\quad d_i=M_i-K_{i+1}\ge0,\quad
 e_g=c-M_g-M_{g-1}>0,\quad
 X_g=K_ge_g-R+M_g+M_{g-1}.
\]
Then \(\sum_iM_id_i-\sum_gX_g=\sigma=RL-cE\). Each donor has full target \(i+1\); other packets can use any target except \(i,i+1\). The pure ladder gives \(jp\) separated derivative rows using \(p\ge j+1\) distinct labels of a donor with \(d_i=j\ge1\), including weight \(j+1\) at each evaluation when its ordinary row is counted.

For use with overflow, a packet of \(p\) distinct colors at a donor of class \(j\ge1\), \(p\ge j+1\), can instead give \(p(p-1)\) derivatives and weight \(p\) at each evaluation, charging \(p(p-1-j)\) against the donor's available \([-X_{i+1}]_+\). Indeed in FIRST_GAP (4) take \(J_v\) to be all the other labels of this packet at evaluation \(v\). The full kernel \(W_i\) has dimension \(j\) and its restrictions to any \(j\) coordinates are invertible, on the same open as for the ladder. Thus the missing coefficient quotient has dimension \(p-1-j\) at each evaluation. Omit any \(j\) coordinates from \(J_v\) to obtain representatives of a basis. Each remaining representative uses one separate exterior zero row in the surjectivity test of (4): put its third factor at the incoming evaluation and its projected middle vector at the full image of that representative. The sum of charges leaves at least \(K_{i+1}e_{i+1}\) exterior rows for a full ordinary base. This tests surjectivity simultaneously at all filled evaluations of that donor, before any receiving projection. Distinct colors give nonzero divided differences on all of \(J_v\). The plain packets are separated by the extra small velocity factor as in SECOND_GAP §1.

Consequently one may combine these packets with the plain ones and use exactly the slot-load test: distinct slots among \(e_g\) within each packet, total weight at most \(K_g\) per slot and total derivatives at least \(X_g\). Each label is used by at most one packet at its donor. This uses actual ordinary relations and kernel directions, not a virtual count of derivatives. The only charged packet needed below has \(j=2,p=4\), cost four.

## 2. One transport lemma at all positive classes

Fix a class \(j\ge1\) with \(n\) senders, of positive label margins \(S_i\le M_i\), and prescribed label margins \(Q_g\) on the \(a\) receivers with equal total. Put \(P=j+1,\ H=2j+1\). The following are sufficient to realize these margins by packets of sizes \(P,\ldots,H\):
\[
\begin{gathered}
  a\ge8,\quad 4\le n\le a,\quad
  \min S\ge H(\lceil a/n\rceil+1),\qquad \min Q\ge2H,\\
  \sum S-H(a+n-1)\ge
    \max\{\max S+2\max Q,\ 2\max S+\max Q\}.
\end{gathered}                                                     \tag{1}
\]
Only the own and full targets of a sender are forbidden.

Cyclically order the \(n\) senders. Match every consecutive pair to a distinct permitted common target. Each pair sees at least \(a-4\) choices, and more than \(a-4\ge4\) pairs see every target in their union: any target misses at most two senders and so at most four pairs. Hall's condition holds. This gives an alternating cycle. Attach the remaining \(a-n\) targets as leaves, each sender getting at most \(\lceil(a-n)/n\rceil\) of them. If any remain, each sees at least \(n-2\ge2\) senders, and any three see all senders, proving Hall with the indicated capacities. Removing one cycle edge leaves a spanning tree of sender degrees at most \(\lceil a/n\rceil+1\) and target degrees at most two.

Process leaves inward. For a leaf margin congruent to \(r\pmod P,\ 0\le r<P\), put no packet on the edge if \(r=0\), and one of size \(P+r\) otherwise. Subtract from both endpoints; (1) leaves every margin nonnegative even at full degree. The processed leaf's residual is divisible by \(P\). The final vertex also has divisible margin by equality of the two totals. Divide these residuals by \(P\). Single senders miss at most two targets, two distinct senders together miss at most one, and three see all. Thus the last inequality in (1) guarantees all integral transportation inequalities after the tree expenses. Match copies of the units, one plain packet of size \(P\) per match, on the original permitted graph.

Several classes may use this lemma together. For class \(j\) require \(e_g\ge2j+1\), and at each receiver place its packets consecutively modulo \(e_g\) in a separate ordering of that class. Hence the following two inequalities suffice for actual rank, with \(Q_{jg}\) the prescribed margins:
\[
 \sum_j j Q_{jg}\ge X_g,\qquad
 \sum_j(j+1)\left\lceil Q_{jg}/e_g\right\rceil\le K_g.                   \tag{2}
\]
These statements are independent of the numerical gap.

## 3. Uniform analytic part for the third gap

Set \(t=c-L=3\). Use
\[
 R=\left\lceil ab/2+\frac{3ab}{2(2a+2b-1)}\right\rceil,\qquad
 M_i=\lfloor(i+1)R/a\rfloor-\lfloor iR/a\rfloor .
\]
First assume \(a\ge25,\ b\ge\max(696,6a)\), and exclude the direct four-owner test \(R=\lceil a(2b+3)/4\rceil\) (its width condition \(b\ge17\) holds). Put \(m=\lfloor b/2\rfloor\ge\max(348,3a)\). Since the unrounded rank is below \(a(2b+3)/4\), failure of that test gives
\[
 9/7\le3b/(2a+2b-1)\le 2R/a-b<3/2 .
\]
The two-term sums of cyclic counts are floors or ceilings of \(2R/a\); hence all \(d_i\in\{1,2\}\), and their counts \(n_1,n_2\) satisfy \(n_1\ge a/2,\ n_2\ge2a/7\).

For even \(b=2m\) let \(h=R-am\); then \(9a/14\le h<3a/4\) and the cyclic counts are \(m,m+1\). For odd \(b=2m+1\) put \(h=R-a(m+1)\); then \(a/7\le h<a/4\) and the counts are \(m+1,m+2\). The table lists \(X_g\) ordered by previous and current counts, writing L for low and H for high only in this table:
    
| parity | LL | LH | HL | HH |
|---|---:|---:|---:|---:|
| even | absent | \(2m-a-h+1\) | \(2m-h+1\) | \(m-a-h+3\) |
| odd | \(2m-a-h+2\) | \(m-2a-h+4\) | \(m-a-h+3\) | absent |

These follow by \(e_g=a+1-d_{g-1}\). In particular \(e_g\ge a-1,\ K_g\ge m-1,\ m/4\le X_g\le2m+3\). Define
\[
 N_j=\sum_{i:\,d_i=j}M_i,\quad T=N_1+2N_2,\quad
 Z_g=X_g+\lfloor(g+1)\sigma/a\rfloor-\lfloor g\sigma/a\rfloor .
\]
Then \(\sum Z_g=T\), and \(Z_g\le5m/2\) because \(0\le\sigma<2a+2b-1\le2a+4m+1\). Round \(N_2 Z_g/T\) up or down with sum \(N_2\) (largest fractional parts first). Call these integers \(Q_{2g}\), and take \(Q_{1g}=Z_g-2Q_{2g}\). Their sums are \(N_2,N_1\) respectively and \(Q_{1g}\) differs from \(N_1 Z_g/T\) by at most two.

We have \(T\le3a(m+2)/2\), \(N_2\ge2am/7\), \(N_1\ge am/2\). Thus \(Q_{2g}\ge m^2/(21(m+2))-1>10\) and \(Q_{1g}\ge m^2/(12(m+2))-2>6\). Both sender classes have \(n\ge8,\ a/n\le7/2\), so their sender margins \(S_i=M_i\ge m\) more than suffice. The last left side of (1) is at least \(n(m-45/2)>7m\), whereas the right side is at most \(6m+2\). Finally (2) follows by
\[
 2\lceil Q_{1g}/e_g\rceil+3\lceil Q_{2g}/e_g\rceil
 \le 2Z_g/e_g+5\le 5m/(a-1)+5\le m-1 .
\]
This proves the whole stated analytic range without an integrality or parity premise.

For \(a\ge116\), a failure of the canonical nonnegative test implies this width automatically. Indeed
\[
 E=\lfloor abL/(2L+3)\rfloor,\qquad
 \frac{ab}{2L+3}-\frac a4
 =\frac{a(2b-2a+1)}{4(2a+2b-1)}>1/L
\]
(the last inequality already follows from \(aL>4(2L+3)\)). Then \(E/L>a/4\). The canonical \(s\) with \(s(L-s+1)\le E<(s+1)(L-s)\) satisfies \(s\ge\lfloor a/4\rfloor\), and \(sL<E\) forces \(L>s(s+1)>(a/4-1)a/4\ge7a\). Hence \(b\ge6a\ge696\).

## 4. Exact finite complement

The axes through eight are inherited. At \(9\le a<25\) the four-owner theorem covers \(2b>(3a-1)(2a-1)\). At \(25\le a<116\) section 3 covers \(b\ge696\), since \(6a\le690\). The closed complement enumerated by third_gap.py has the following disjoint counts:

| Gate | Pairs |
|---|---:|
| G49B | 626 |
| Direct four-owner | 6,969 |
| Canonical nonnegative, including equality | 53,945 |
| Sections 2–3 exact pointwise transport | 7,995 |
| Verified packet allocations | 607 |
| Joint residual | 8 |
| Total | 70,150 |

The pointwise transport test uses the exact margins of §3 and checks all of (1),(2), not the coarse analytic estimates. For the packet branch, generation is only a search over integer allocations. The separate verifier uses the original margins, tests permitted donors and targets, packet sizes, disjoint label budgets, allowed charge and available overflow, actual delivery, and the slot weights. Within one packet put the labels in distinct least-loaded slots. The one charged packet is from donor 12 to receiver 1 in \((a,b)=(14,43)\) with zero-based indices. The 156,501 generated packet records are hashed in order in the log. Failure of a search would not prove failure of a geometry.

For each of the eight remaining pairs use the joint quotient of FIRST_GAP §5. The companion third_gap_residual.py verifies its full charts and the leading square in the final transpose over \(\mathbf F_{1009}\). The ordinary, kernel and overflow matrices are formed jointly. Results follow, with seed 7 except seed 8 for the seventh row:

| \((a,b)\) | ordinary base | joint size | rank |
|---|---:|---:|---:|
| (9,9) | 308 | \(35\times34\) | 34 |
| (10,10) | 420 | \(56\times50\) | 50 |
| (11,16) | 837 | \(85\times84\) | 84 |
| (12,12) | 750 | \(85\times66\) | 66 |
| (12,14) | 880 | \(85\times82\) | 82 |
| (19,22) | 3657 | \(216\times195\) | 195 |
| (20,20) | 3688 | \(224\times192\) | 192 |
| (24,24) | 6466 | \(340\times254\) | 254 |

All dot products have lengths at most 400; factors are reduced, with at most one further factor in the accumulated lifts. Even \(400^2\,1009^3<2^{63}\), so the signed 64-bit calculations are exact. Every chart used to form the rational quotient and its relations has unit pivots. These nonzero minors lift to characteristic zero by the argument of FIRST_GAP §5; no relation from an accidental modular rank loss is used. Reversing the actual-row degenerations gives a genuine nonzero integer tangent minor, hence the bounded integer witness by coordinatewise interpolation since the degree is at most \(2abc\).

Run python3 third_gap.py and python3 third_gap_residual.py with assertions enabled and NumPy available for the latter. Compare the corresponding .log files; the joint SHA-256 values are for the whole reduced joint matrix as unsigned little-endian 16-bit entries in row-major order. These computations are confined to the specified finite complement; the infinite part is proved above.

Frozen second-gap dependency: [SECOND_GAP §1](https://github.com/miracleyacchi-lab/open-math-research/blob/6ca201c9358e479bda99f089e3dc1501e9db60e8/Friedland/Workstreams/RECT-H3/2026-12-16/second-gap-and-donor-packing-limits/SECOND_GAP.md). Independent review also checked that none of the 626 G49B selections in the bounded gate has equal first and second axes.
