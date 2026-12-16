# Adding the large discount without a second allocation search

**Status: mathematical consequence, not a separately compiled Lean theorem.** Retain the notation and hypotheses of INTERVAL_ENVELOPE, and use the third family in `Discount.triple_grid`. For the third family let
\[
  D=j(2j-2),\qquad 2j\le a,\qquad 2j<X\le Y,\qquad
  Y-2j+2\le b,\qquad GX\ge DL.
\]
Every integer width in \([X,Y]\) is available with discount \(D\).

For fixed nonnegative \(r\) (the number of large-discount packets), put \(H=jc-R\). Choose \(N\), the total number of ordinary packets, from
\[
 N_{\min}=\max(0,\lceil(c-Yr)/Q\rceil,\lceil(H-Dr)/j\rceil),
 \qquad N_{\max}=\lfloor(c-Xr)/P\rfloor.
\]
These are signed integer operations. Reject an empty interval. If \(d=Q-jt\ge0\) take \(N=N_{\min}\), otherwise take \(N=N_{\max}\). There is an allocation with these three families and this value of \(r\) if and only if
\[
  Ht+dN+(X-Dt)r\le c.                                             \tag{3}
\]

Indeed let \(m\) of the \(N\) ordinary packets have discount \(j\), the others discount \(j-1\). The exact width and owner tests are
\[
 PN+tm+Xr\le c\le QN+Yr,\qquad
 H\le(j-1)N+m+Dr,\qquad 0\le m\le N.
\]
After imposing the bounds on \(N\), choose \(m=\min(N,\lfloor(c-PN-Xr)/t\rfloor)\). The width tests and \(0\le m\le N\) follow immediately. The owner test with \(m=N\) is in the lower bound for \(N\); with the floor it is exactly (3). These two tests are jointly equivalent to the test with the minimum. The cheapest endpoint of the interval for \(N\) follows from the sign of \(d\). Conversely every paid allocation necessarily satisfies all the same inequalities. Taking a feasible \(r\) in the finite range \(0\le r\le\lfloor c/X\rfloor\) now suffices without any search over the ordinary multiplicities or individual widths. This is an equivalence only for this restricted catalogue of three genuine packet types.

For the three application keys, all with \(j=2\), one can fix the widths and directly use `triple_grid`:

| (a,b) | top c | R | (P,Q,X) | counts of type 0, 1, 2 |
|---|---:|---:|---|---|
| (15,64) | 419 | 811 | (16,31,62) | (1,13,0) |
| (18,50) | 413 | 776 | (9,17,33) | (0,1,12) |
| (19,34) | 315 | 556 | (5,9,17) | (0,1,18) |

For example the first width is \(16+13\cdot31=419\), and its price is \(31+13\cdot60=811\). Each column follows by substitution in the price inequalities. In each row the rank is constant over the four integers from \(c-3\) to \(c\), as
\((R-1)L<(ab-R+1)(c-3)\) and \((ab-R)c\le RL\). Projection gives a complex witness on the smaller third axis, then the grid theorem enforces the smaller grid bound. This is a mathematical deduction, not a declaration that those three application proofs have separately passed Lean.
