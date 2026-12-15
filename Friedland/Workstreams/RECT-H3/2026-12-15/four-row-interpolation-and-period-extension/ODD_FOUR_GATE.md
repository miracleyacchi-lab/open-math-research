# The odd four-row range covered by the same genuine first derivative

In strict H3 with \(a=4\), let \(r=\lceil4bc/(b+c+2)\rceil\) be odd and set \(m=(r-1)/2,\ n=(r+1)/2\). Put \(\sigma=r(b+c+2)-4bc\). The following is sufficient for H3:
\[
                     \sigma\ \ge\ |3b+c-2r-2|.
\]
Together with EVEN_FOUR this yields a broad two-parity result. No coverage is claimed when the displayed odd condition fails.

## A one-sided version of the proof

Keep \(m\) moving labels in one two-plane and \(n\) in the other. At zero, the argument of EVEN_FOUR §1 shows that the transverse conormal is a map from a \((c-n)\)-space into the annihilator of the \(n\) rank-one pair tensors of the other plane. Its quotient first-space dimension is \(k=2b-n\); the genuine ordinary and first-order rows at each of the \(m\) receiving labels supply \(d=m-b+2\) scalar rows. The proof of EVEN_FOUR §§2–3 is one-sided: it uses \(m\) for the moving label count and \(k\) for the number of unknown polynomial columns, and requires
\[
 m\ge b,\quad c-n\ge1,\quad k\ge d,\quad md\ge k(c-n).
\]
These conditions must also hold after interchanging the sides. Indeed \(r\ge2b+1\), \(r\le3b-2\) and \(c>b\) imply \(m,n\ge b\), \(k-d=3b-r-2\ge0\), and \(c-n\ge1\). For the latter use \(c\ge b+3\) for an odd rank, since the two smaller third dimensions have rank \(2b\); then \(2c-4bc/(b+c+2)=2c(c-b+2)/(b+c+2)>2\), so \(r\le2c-2\). Apply the same inequality to the other side.

There are two endpoint details not needed in the prior proof with \(D=m-b\ge1\).
* When \(n=b\), the kernel of a generic surjection \(H\otimes B\to\mathbb C^b\) is the graph of an invertible linear operator on \(B\) with simple spectrum. Its \(b\) eigenvectors lift to \(b\) independent rank-one products, with distinct first-factor slopes. Thus the quotient may still be treated as a general linear map. When \(n>b\), the companion-pencil example of EVEN_FOUR gives the required generic quotient without alteration.
* When \(m=b\), the \(d=2\) rows are both ordinary rows; no markers or derivative polynomials are needed. In this case choose all first-factor polynomial coordinates \(P_0,\ldots,P_{b-1}\). The two blocks \(h_1\otimes B\) and \(h_2\otimes B\) can be sent by the unrestricted quotient \(P\) to any two independent lists of vector-valued coefficients of degree below \(b\). The two bins of §3 are realizable this way, since each width is at most \(k\le b\). No derivative bin is reserved. In either case the arbitrary-rounding argument of §3 then applies unchanged.

The resulting two one-sided open rank conditions intersect on the common unrestricted factors. The genuine derivative and grid argument of EVEN_FOUR therefore applies.

## Arithmetic and a real limitation of the gate

The two capacities are
\[
 A=m(m-b+2)-(2b-n)(c-n),\qquad
 B=n(n-b+2)-(2b-m)(c-m).
\]
They satisfy \(A+B=\sigma\) and \(A-B=3b+c-2r-2\), hence both are nonnegative precisely under the claimed inequality. For any integer split \(m+n=r\) with both sides at least \(b\), the same difference before specializing \(n=m+1\) is \((m-n)(2r-3b-c+2)\). Thus balancing the split minimizes the imbalance; if the stated gate fails, no alternative split passes these **particular** one-sided capacity checks. This says nothing about the actual full H3 rank.

Indeed there is an infinite family outside the gate: \(b=30j+10,\ c=60j+20,\ r=80j+25\) for every integer \(j\ge0\). Its strict dimension inequalities hold, \(\sigma=10j\) certifies the stated ceiling, and \(|3b+c-2r-2|=10j+2\). In this family exactly one scalar equation is missing in the smaller of the two capacity counts. A proof beyond this first-order construction is still required.
