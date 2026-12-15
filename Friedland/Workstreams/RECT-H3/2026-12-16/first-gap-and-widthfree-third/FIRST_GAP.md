# First gap with no width or parity gate: the full-pivot overflow lemma

**M+C.** Let \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\). At **every** \(c=L+1\) the actual affine tangent spaces at \(R=\lceil abc/(L+c)\rceil\) general rank-one tensors span the full \(abc\)-dimensional space. In particular the bounded integer-grid H3 witness exists.

This is a first-gap result, not a proof at every positive gap. Section 1 is a general mechanism, not a numerical gate at \(c=L+1\). Unlike a method using only the full-map kernel at each evaluation, it also retains the dependencies of ordinary rows at **overfilled** blocks. These supply genuinely usable directions even with zero total slack.

**Inputs.** Relative to `Friedland/Workstreams/RECT-H3` at `770ee67351d44ac9d36489d8f7579c205863e9e1` use the previous complete small first axes \(4,5,6\) (including the four-row proof and the gap replay for \(5,6\)), `2026-12-15/all-canonical-positive-budgets/PROOF.md` including the equality inputs, and `2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md`. The genuine radial quotient is the one in `2026-12-16/affine-fiber-and-split-global-ranks/SPLIT_GLOBAL.md` §2. We re-state the rows to specify exactly what the new overflow takes from that quotient. No general-position claim about independent substitute tangent spaces is used.

## 1. Transfer of hidden full-pivot directions

Work over \(\mathbf C\). Give the cyclic owners \(h\) positive label counts \(M_h<b\) summing to \(R\), middle bases \(Y_h=[y_{hi}]\), third columns \(Z_h=[z_{hi}]\), and quotient maps \(P_g\) with kernels the images of \(Y_g\). Put
\[
 K_g=b-M_g,\quad f=h+1,\quad F_h=P_fY_h,\quad W_h=\ker F_h,\quad d_h=M_h-K_f.
\]
Assume \(d_h\ge0\), all \(F_h\) onto and \(e_g=c-M_g-M_{g-1}>0\). Let \(Q_g\) quotient the third space by the columns of \([Z_g\ Z_{g-1}]\), assumed independent. These are simultaneous open conditions on the independent basis and third choices. Set
\[
 N_g=R-M_g-M_{g-1},\qquad X_g=K_ge_g-N_g .
\]
We call a source exterior to \(g\) if it is not \(g,g-1\).

Use first factors
\(\mathbf e_h+\delta(s_i\mathbf e_f+\theta\sum_{k\notin\{h,f\}}v_{ik}\mathbf e_k)\), abbreviating source indices within formulas and taking distinct full slopes \(s_i\). In the radial limit \(\delta\to0\), the third arms discard the \(Y_g\) fibers. The middle arms supply the own third slots at \(g\); the ordinary first-arm rows are \(P_g y_{hi}\otimes z_{hi}\) separately for \(g\ne h\). At evaluation \(i\) subtract the middle arm at \(i\) in direction \(y_j\) from the third arm at \(j\) in direction \(z_i\), and divide by \(\delta(s_j-s_i)\) for \(j\ne i\). Combining these differences with coefficients \(w_j\), and the full ordinary row with coefficient \(w_i\), gives, for every \(w\in\mathbf C^{M_h}\),
\[
 F_hw\otimes z_i\ \text{at }f,\qquad
 \theta\,D_{hi,k}w\otimes z_i\ \text{at }k\notin\{h,f\},\qquad
 D_{hi,k}w=\sum_{j\ne i}w_j\frac{v_{jk}-v_{ik}}{s_j-s_i}P_k y_j .               \tag{1}
\]
At \(\theta=0\) the full components cover the incoming third slots. In the residual blocks, the ordinary rows are
\[
 O_g:\quad P_g y_\alpha\otimes Q_g z_\alpha
 \qquad(\alpha\text{ exterior label}).
\]
They have generic rank \(\min(N_g,K_ge_g)\): for this test alone every exterior projected pair varies freely. Full-basis restrictions can be imposed after a nonzero minor, by openness. The vectors \(w\in W_h\) in (1) also give rows with components \(D_{hi,k}w\otimes Q_kz_i\), after division by \(\theta\).

**Overflow.** When \(X_f=-U<0\), let \(\lambda\) be a dependency of the \(N_f\) exterior ordinary rows of \(O_f\). Before the incoming third slots are removed, its corresponding combination equals, modulo the own third slots,
\[
             \sum_{i=1}^{M_h} T_i(\lambda)\otimes z_{hi}
 \quad\text{with }T_i(\lambda)\in\mathbf C^{K_f}.
\]
Choose lifts \(F_h w_i(\lambda)=T_i(\lambda)\). Subtract the own-slot terms and (1) with these coefficients, then divide by \(\theta\). This gives a genuine **joint** residual row with components
\[
            -\sum_i D_{hi,k}w_i(\lambda)\otimes Q_kz_{hi}.                      \tag{2}
\]
Different lift choices differ by available \(W_h\) rows. Row operations precede the corresponding limits, so the previously filled slots and ordinary base ranks are still available. In particular \(U\) dependencies, not \(N_f\) new independent rows, are available here.

### Turning a dependency into specified crossed rows when \(d_h=1\)

Partition some labels of a source \(h\) with \(d_h=1\) into disjoint packets. Assign each packet \(A\) one destination \(k\notin\{h,f\}\), a size \(p=|A|\ge2\) and a partition into at least two nonempty color classes. Allow distinct packets with the same destination. Unassigned labels are waste. The full kernel line has all coordinates nonzero on a nonempty open.

Use full slopes \(s_i=\lambda_A+\eta u_i\) with distinct packet centers and distinct \(u_i\) inside each packet. In its assigned direction only, use \(v_{ik}=\eta v_i\) with equal values \(v_i\) within a color class and distinct values across classes. For a packet designated **plain**, multiply these velocities by another scalar \(\zeta\); the other packets will be called **filled**. Use zero velocities on waste, with separate slopes. Take the \(\eta\to0\) limit after (1)–(2): cross-packet terms disappear. In an evaluation \(i\in A\), only the indices \(j\) of other colors in \(A\) remain. Denote this nonempty index set by \(J_i\).

In filled packets, the desired derivatives are all
\[
                     P_k y_{hj}\otimes Q_k z_{hi},\qquad j\in J_i .
\]
Besides the one existing \(W_h\) row at each \(i\), the packet needs
\[
       w(A)=\sum_{i\in A}(|J_i|-1)
             =p(p-1)-\sum_{\text{colors }C}|C|^2                             \tag{3}
\]
additional directions. The sufficient condition is that the sum of these costs at \(h\) be at most \(U=[-X_f]_+\).

To prove sufficiency take \(\zeta\to0\) in (2), retaining only filled packets; normalize the \(W_h\) rows of plain packets by \(1/\zeta\) first. Before the nonzero diagonal divided-difference factors, the map for (2) onto the missing **abstract coefficient** directions is
\[
 \ker O_f^{\mathsf T}\ \longrightarrow\
 \bigoplus_{\text{filled } A,\ i\in A}
       \mathbf C^{J_i}/(W_h|_{J_i}),\qquad
 \lambda\longmapsto (w_i(\lambda)|_{J_i}\bmod W_h|_{J_i})_{A,i}.           \tag{4}
\]
Here \(O_f\) is written with one row per exterior label. The map is independent of lift and the target has precisely the summed dimension (3). For this one test, hold the own and incoming data fixed and generic. For each \(i\) choose coordinate representatives \(e_j\) of a basis on the right (omit one index in \(J_i\)). For each such pair take a separate exterior label \(\alpha\) and specialize
\[
              z_\alpha=z_{hi},\qquad P_f y_\alpha=F_h e_j .
\]
Its ordinary row is zero after quotient, so its unit dependency supplies exactly the indicated basis vector in (4). At least \(K_fe_f\) exterior labels remain and can give a full ordinary base. These choices are legitimate witnesses for an open rank test: exterior projected columns vary freely when testing \(f\); requiring the other owners to be bases, or their third lists independent, is restored by perturbation. On this full ordinary-rank chart the kernel in (4) is a vector bundle and surjectivity is open. This proves (4) generically **before** passing to any receiving projection. Consequently (2) and the individual \(W_h\) rows supply every desired crossed row separately, even across many destinations.

For a plain packet take just a center of one color and all leaves of another. The leaf evaluations each give the center column. At the center evaluation let the internal slope of one distinguished leaf approach that of the center in a final limit and rescale its row by the slope difference. It gives the distinguished leaf column since the kernel coordinate is nonzero. Thus plain packets give exactly \(p\) selected derivative rows, each a single crossed product, with no cost in (4). This argument does not require independent derivative directions.

### Receiver rule

At \(g\), require each incoming packet size \(p\le e_g\), their total size at most \(K_g\), and
\[
 \sum_{\mathrm{incoming}}(p+w)\ \ge X_g,\qquad
 w=w(A)\text{ for a filled packet, zero for a plain packet}.             \tag{5}
\]
Indeed the projected middle columns of all active labels are jointly independent on an open, and the third labels are independent within each packet. Hence their ordinary rows and all the indicated crossed products are independent (use the middle columns as distinct coordinates). All other exterior ordinary products are free to complete until saturation: for this test only, one may vary their projected factors independently of the active labels. No lower bound \(M_h\ge K_g\) on ordinary-only owners is needed. The receiver tests involve only specified pure products, not the auxiliary coefficients of (4). The tests proving (4), the receiver tests, and the full-pivot conditions therefore intersect on a common nonempty open of the original irreducible parameter family. The limiting row spans then fill all residual blocks simultaneously. This proves the rule.

## 2. First-gap counts and the one forbidden pair

Put \(m=\lfloor b/2\rfloor\), \(h=R-am\) and use \(h\) high owners \(M=m+1\), the others low \(M=m\). Here \(h\) denotes a count, not the previous source index. Only sources with \(d=1\) send packets; all others have \(d=0\).

**Even \(b=2m\).** Take the cyclic order of \(h\) consecutive high-low pairs followed by \(n=a-2h>0\) further lows. There are \(D=2h\) senders. The \(h\) lows immediately preceding highs form class A and the \(h\) highs form class B. The \(n\) further lows are the targets. Direct substitution gives:

| Sender | Labels | Full-receiver overflow |
|---|---:|---:|
| A | \(m\) | \(a+h-3\) |
| B | \(m+1\) | \(h-1\) |

Every target has demand \(X=m-h\), \(K=m,\ e=a-1\). All others have \(X\le0\). Only one A sender, the last low in cyclic order, is itself a target, producing just one forbidden sender-target pair. In the file order this is row zero, column zero.

**Odd \(b=2m+1\).** Put \(k=a-h\ge1\). Take \(k\) consecutive low-high pairs followed by \(D=h-k>0\) further highs. The senders are the \(D\) highs with high successors, each with \(m+1\) labels and \(h-2\) overflow. The \(n=2k\) targets are the lows, then the highs immediately after a low:

| Target | Demand \(X\) | \(K\) | \(e\) |
|---|---:|---:|---:|
| Low | \(m+k\) | \(m+1\) | \(a-1\) |
| High | \(m-h+1\) | \(m\) | \(a-1\) |

All other \(X\) are nonpositive. Only the high of the last low-high pair is both sender and target, and the forbidden pair is placed at row zero, column \(k\) in the files. In both parity cases every sender's full destination lies outside the target list.

## 3. A direct integer transport lemma

The following is the exact gate `transport` in `first_gap.py`. A filled star with one center and \(p-1\) leaves costs \(p-2\) in (3) and delivers \(2p-2\) derivatives. Give the senders distinct targets for their filled stars as follows.

* Even: assume \(h\ge2\). Split \(u=a+h-3\) into two positive halves, rounded either way. Each A sender uses two stars with those costs to the **same** target, of total size \(u+4\). Each B sender uses one of size \(h+1\). Require \(\lceil u/2\rceil+2,h+1\le a-1\). The minimum remaining sender capacity is \(m-a-h-1\); the minimum remaining demand is \(m-2a-3h+2\); total remaining demand is \(n(m-h)-h(2a+4h-2)\).
* Odd: assume \(k\le D,\ h\ge3\). Give each sender one star of size \(h\), covering all \(k\) lows first. The remaining sender capacity is \(m+1-h\). Remaining low demand is \(m+k-2h+2\), remaining high demand \(m-h+1\) with a further subtraction \(2h-2\) at a high receiving a star. The total remaining demand is \(k(2m+k-h+1)-D(2h-2)\).

Write \(W\) for the number of interchangeable senders from which the one forbidden sender must be chosen, \(H\) for the size of the target class containing the forbidden target, \(s\) for a bound on the number of filled packets of each such sender. Use \((W,H,s)=(h,n,2)\) for even \(b\), and \((D,k,1)\) for odd \(b\). Require
\[
 D\le n\le3D,\quad
 \text{minimum capacity}\ge12,\quad\text{minimum demand}\ge6,\quad
 \text{total demand}\ge12D,\qquad D+n+H-1<W(H-s).                    \tag{6}
\]

Total remaining capacity is at least total remaining demand: their difference is exactly \(\sigma=RL-cE\ge0\) by summing the counts, since all overflows in these allocations were spent and all displayed target demands are positive. Discard enough remaining capacity to reach equality while keeping every capacity at least 12. We fill the remaining transportation table by plain packets of sizes 2 and 3. Let \(\alpha,\beta\) count odd row and column sums. They have the same parity. If \(\alpha\ge\beta\), place one triple in each odd row, one at each odd column and the remainder in pairs at different even columns. There are enough such columns since \(n\ge D\). If \(\beta>\alpha\), place one triple in each odd column and allocate one to every odd row, then distribute the remaining triples in pairs among the rows. An odd row accommodates three triples and an even row four, so \(n\le3D\) suffices. At most \(n\) triples are used. For the remaining even table divide by two and use the usual monotone corner rule: put the smaller outstanding margin into the first available cell and advance the exhausted row or column. Use a pair per unit. Its nonzero cells form a monotone path, with at most \(D+H-1\) nonzero cells in the specified \(H\) columns even if other columns intervene. By (6) at least one of the \(W\) senders therefore misses some target of that class even after including its at most \(s\) filled packets. Identify this sender and this missed target as the forbidden pair by permuting the physical labels within their classes. This is legitimate by the one-overlap descriptions in §2.

Each plain packet has size at most 3. The total activated label count at an even target or odd high target is at most its original demand, hence at most \(K_g\). At an odd low it is \(m+k-(h-2)\le m+1\) since \(h-k=D\ge1\). Thus all conditions of §1 hold.

## 4. Infinite ranges and exact remainder

Let \(a\ge116\). If the canonical nonnegative proof does not apply, take \(j\) with \(j(L-j+1)\le E<(j+1)(L-j)\) in the increasing range; then \(jL<E\). We have \(E=\lfloor abL/(2L+1)\rfloor\) and \(E/L>a/4\): indeed \(ab/(2L+1)-a/4=a(2b-2a+3)/(4(2L+1))>1/L\) for these dimensions. Thus \(j\ge\lfloor a/4\rfloor\). The inequalities force \(L>j(j+1)>(a/4-1)(a/4)\ge7a\), hence \(b\ge6a\).

Now \(R=\lceil ab/2+ab/(4a+4b-6)\rceil\). If the four-owner direct rounding gate does not apply, for even \(b\) we have \(3a/14\le h<a/4\); for odd \(b\), \(5a/7\le h<3a/4\). In either case \(m\ge3a\). These imply the packet-size gates and \(D\le n\le3D\), with \(D\ge3a/7\) and \(n\ge a/2\). The minimum remaining capacity is at least \(3a-a-a/4-1>12\) and minimum remaining demand at least \(a/4+2\), so the total exceeds \(12D\). Finally \(D+n+H-1<2a\) while \(W(H-s)\) is at least \((3a/14)(a/2-2)\) in the even case and \((3a/7)(a/4-1)\) in the odd case, both greater than \(2a\). This proves (6).

For \(7\le a<116\) the four-owner theorem covers \(2b>(a-1)(2a-3)\). The remaining closed interval \(a\le b\le\lfloor(a-1)(2a-3)/2\rfloor\) is enumerated in `first_gap.py`, with exact integer arithmetic:

| Gate | Count |
|---|---:|
| Canonical nonnegative including equality | 316,127 |
| Direct four-owner \(R=\lceil a(2b+1)/4\rceil,\ b\ge11\) | 149,179 |
| Section 3 transport | 24,941 |
| Locked packet tables | 223 |
| Direct joint residual, §5 | 3 |
| Total | 490,473 |

In `first_gap_packets.json` every row after \((a,b)\) lists sender, target, packet size, cost and multiplicity (zero-based indices). Positive costs use the listed color partitions in the verifier via (3); zero means plain. The verifier checks the entire resource and receiver inequalities and forbidden pair, and checks exact equality of the locked key set with the remaining inputs assigned that branch. The optimizer used for discovery is not needed for verification.

## 5. Three finite actual-rank certificates

`first_gap_residual.py` proves the three remaining cases by the **joint** formula (2), without a color decomposition. It uses the balanced cyclic floor differences of \(R/a\) as counts, seed 7, and \(\mathbf F_{1009}\). For each middle basis \(Y_h=[I;B_h]\), take \(P_h=[-B_h\ I]\). Third labels and partial velocities are generated explicitly and full slopes are the label indices. For \(H_g=[Z_g\ Z_{g-1}]\) use a right null basis of \(H_g^{\mathsf T}\), transposed, as \(Q_g\); the last \(M_{g-1}\) rows of a left inverse of \(H_g\) extract incoming coefficients on its span. Form the ordinary matrix \(O_g\). When it has more columns than rows, project the residuals by right multiplication with a right null basis. When it has more rows, obtain its actual relation basis \(\lambda\) by the transposed operation. At equal sizes use the same full chart. All leading square charts are verified invertible.

For a relation the lifted coefficient array is a right inverse of \(F_{g-1}\) applied to
\(\sum_\alpha \lambda_\alpha P_g y_\alpha \otimes C_g z_\alpha\), where \(C_g\) is the incoming extractor. This is exactly the collection of \(T_i\) in §1. Build the ordinary-kernel derivative rows (1) with \(w\in W_h\), and (2), horizontally across the projected residual targets. The final right-null test on the transpose verifies an invertible leading square of the entire residual column width. The ordinary base rank and the resulting row/column sizes are:

| \((a,b,c)\) | Base | Joint size | Joint rank |
|---|---:|---:|---:|
| \(12,14,25\) | 836 | \(54\times40\) | 40 |
| \(19,20,38\) | 3218 | \(126\times91\) | 91 |
| \(20,20,39\) | 3588 | \(129\times98\) | 98 |

All arithmetic in these three instances is exact signed 64-bit: reduced factors are below 1009, the longest inner products have fewer than 400 terms and at most one extra reduced factor before reduction; even the unsubtracted sums of all lifted contributions are bounded by \(400^2\,1009^3<2^{63}\). All denominators and chart pivots are units. Kernel and cokernel dimensions in this calculation are maximal-rank charts for the preceding matrices, so the rational constructions lift from these modular minors to characteristic zero. In particular the relations used for (2) are obtained on those charts, not asserted to lift from an accidental modular rank drop.

Run `python3 first_gap.py` and `python3 first_gap_residual.py` with Python 3 and NumPy, assertions enabled; compare `first_gap.log` and `first_gap_residual.log`. The latter includes SHA-256 of the entire joint residual matrix in row-major unsigned little-endian 16-bit representation. Lifting the successive actual-row limits gives a nonzero genuine tangent minor, of degree at most \(2abc\) with integer coefficients in the original factors. Coordinatewise interpolation gives the bounded H3 grid point as in the existing reductions. This proves the claimed first-gap statement, without a formalization claim.
