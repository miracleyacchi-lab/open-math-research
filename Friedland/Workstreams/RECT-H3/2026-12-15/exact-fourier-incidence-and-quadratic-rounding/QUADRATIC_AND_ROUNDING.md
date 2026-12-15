# Consequences of exact Fourier incidence: quadratic width and modular periods

Use the [exact local incidence theorem](LOCAL_INCIDENCE.md) for the
actual normalized high-normal graph. Set
\[
 d=k(b-1)-\eta,\quad a\ge2k+3,\quad 1-k\le\eta\le a-2k-3,\quad
 \alpha=k(a-1)+\eta,\quad C=a-k-2-\eta,\quad E=(k+1)b+C .
\]
Let \(\sigma=rL-cE\), \(T=(k+1)c-r\). Recall
\(\alpha c-LT=\sigma\). In a positive block with \(e\ge k\), take
\[
       u=\lceil Le/\alpha\rceil,\quad n=(k+1)u-e.
\]
The exact local budget is \(Ee\le\alpha n\); additionally the
normalized block needs \(e<u,\ 3e\le n<b\).
A block with \(e=0,u=1,n=k+1<b\) is always available here.
Consequently any partition of \(T\) into admissible \(e_i\)
whose \(u\)-costs sum to at most \(c\) is sufficient:
add \(e=0\) blocks to fill the remaining \(u\) budget.
The total \(n\) is then exactly \(r\). This makes all the
following results true tangent rank statements, with the
original integer-grid bridge.

## A smaller uniform width for all the high-normal strips (M)

If \(b\ge2a^2\), full H3 holds under either
\[
                 \alpha\mid L,\qquad
                 \sigma\ge 2a(\alpha-1).
\]
Here \(\eta\) may have either allowed sign. This replaces
the width \(100a^2\) in the preceding local-incidence corollary.

Write \(x=\alpha/(k+1)\), \(X=a-k-1\). The previously proved
critical bounds \(T<xX,\ T\ge k\) hold here:
\(r-1\ge (X-1)b,\ E+1\le(k+2)b,\ X-1\ge k+1\),
and \(\alpha\ge k(2k+1)+1\) in the lower-bound computation.
For \(k\ge3\) these same estimates give \(T\ge4k\) since
\((k+1)(\alpha-1)/(k+2)>4k\).
If \(k\le2\), set \(p=\lceil x\rceil-1\ge2k-1\).
Otherwise set
\[
  p=\min\left(\lceil x\rceil-1,\ 
            \left\lfloor(1-1/(2k+1))x\right\rfloor\right)
        \ge2k-2 .
\]
In both cases \(p\ge x/2\). For \(k\ge3\), this follows
from \(x\ge2k-1+2/(k+1)\), including the possible loss
of one in the floor. Put \(J=\lceil T/p\rceil\le2a\).
We can partition \(T\) into \(J\) integers in \([k,p]\):
if \(p\ge2k-1\), \((J-1)p\ge Jk-1\) for \(J\ge2\).
For \(p\ge2k-2,\ k\ge3\), the same inequality holds
for \(J\ge3\); use \(T\ge4k\) for the smaller \(J\).

For each part \(e\), \(n< Ee/\alpha+k+1\).
If \(k\le2\), this is at most
\(b-b/\alpha+C/(k+1)+k+1\) before making the inequality strict;
\(b/\alpha>2a/(k+1)\) dominates the two additions because
\(\alpha\le(k+1)(a-3),\ C\le a-3\).
For \(k\ge3\), the cap instead gives
\(n< b-b/(2k+1)+C/(k+1)+k+1<b\).
Here \(b/(2k+1)>2a\) and \(C/(k+1)+k+1<2a\).
Also \(L/\alpha>1\) and \(E/\alpha\ge3\) from
\(b\ge2a^2,\ \alpha\le(k+1)(a-3)\); hence \(e<u\), \(3e\le n\).
The numerators of the individual ceiling losses are
integers between \(0\) and \(\alpha-1\). With at most \(2a\)
parts, either displayed global condition guarantees
\(\sum u_i\le c\) using the identity at the start.

## At \(d=b-1\): all but possibly the largest \(c\), and a gcd rule (M)

Assume \(a\ge5,\ b\ge a^2,\ d=b-1\). Then every admissible
\(c\) **except possibly the largest** is proved, with no congruence
hypothesis. All admissible \(c\), including the largest, are proved
if \(\gcd(b-1,a-1)\ge3\). These statements improve the
single residue \(b\equiv1\bmod(a-1)\) of the earlier split-band proof.

Here \(k=1,\eta=0,\alpha=a-1,\ p=\lfloor(a-2)/2\rfloor\).
For every part \(1\le e\le p\) the local block is admissible:
\[
 n< b-b/\alpha+(a-3)/2+2<b,\qquad
 L/\alpha>1,\quad E/\alpha\ge3 .
\]
Also \(T\le a(a-3)/2\), by the critical strict bound
\(T<(a-1)(a-2)/2\), whose right side is an integer.
In particular \(\lceil T/p\rceil\le a\)
(check \(p=(a-3)/2\) if \(a\) is odd, \(p=(a-2)/2\) otherwise).
Splitting into these at most \(a\) parts incurs ceiling numerator
loss at most \(a(a-2)\). If \(c\) is not the largest
admissible value with this \(E\), then \(\sigma\ge E>a(a-2)\),
because decreasing \(c\) by one raises \(\sigma\) by \(E\)
and the largest value has \(\sigma\ge0\).
This proves the first claim.

For the gcd claim, let \(g=\gcd(b-1,a-1)=\gcd(L,\alpha)\) and
\(m_0=\alpha/g\). If \(g\ge3\), then \(m_0\le p\).
Take \(\rho=m_0\lfloor p/m_0\rfloor\), split \(T\) into parts
of size \(\rho\) and at most one positive leftover \(<\rho\).
The full parts have no numerator loss, so the total \(u\)-cost
is exactly \(\lceil LT/\alpha\rceil\le c\), and every individual
part remains admissible. This proves the claim for all residues
of \(a,b\) satisfying that gcd rule.

As an additional check on the smallest first axes, the same
argument proves every \(c\) in this \(b\ge a^2\) regime for
\(a=5,6,8\), without a gcd condition. It suffices to check the
largest \(c\); it is the floor of \(rL/E\) (the critical interval
has width \(abL/[E(E+1)]>1\) at these sizes and the upper
endpoint is strict with respect to the shape). At \(a=5\)
this floor is \(3b/2+1\) for even \(b\), and \((3b+3)/2\)
for odd \(b\), by \(rL/E=(3b+4)/2-5/(b+1)\).
The respective \(T\)'s are 4,5 and the slacks \(2b-8,b-9\)
cover the costs of unit parts. For \(a=6\) it is \(2b+3\);
\(T=9,\sigma=b-21\). Four parts of size two and one of
size one incur at most 18 numerator loss for all residues
modulo 5, and for \(b=36,37,38\) incur exactly \(0,16,7\)
respectively, each within the slack. For \(a=8\) it is
\(3b+7\); \(T=19,\sigma=2b-65\ge63\) covers the at most
42 loss of six parts of size three and one of size one.
These floor formulas follow by elementary division of \(rL\) by \(E\).
None of these arguments claims the exceptional largest \(c\)
for general \(a\) and gcd equal to 1 or 2.

## A perfect quadratic-width family with unbounded \(k\) (M)

For every positive odd integer \(t\), take
\[
   a=5t+2,\qquad k=2t,\qquad
   \alpha=10t^2+1,\qquad b=50t^2-5t+5,\qquad
   c=5(30t^2-5t+3)/2 .
\]
These give \(d=kb-1\) (so \(\eta=1-k,\ q=1\)),
\(L=5\alpha,\ E=(10t+4)\alpha=2a\alpha\), and
\(r=(2a)(30t^2-5t+3)/2\).
In particular \(\sigma=0,\ c=rL/E\) is integral, and the
critical ceiling is exactly \(r\). Algebra gives strict admissibility:
\(a\le b\), \(c-b=25t^2-(15/2)t+5/2>0\), and
\(c<(a-1)(b-1)\) follows already from \(c<r<(a-1)(b-1)\).
The identity \(E=L+d\) verifies the asserted normal
dimension, and the range of \(\eta\) holds since \(a\ge2k+3\).

Here \(T=r/(2a)=(30t^2-5t+3)/2\).
Use positive parts \(k\le e\le p=\lceil\alpha/(k+1)\rceil-1\);
\(p=5t-3\) for odd \(t\ge3\) and \(p=3\) at \(t=1\).
Thus \(p\ge2k-1\), \(T\ge k\), and a partition exists by the
same integer interval argument. The local \(u=5e,\ n=(2a)e\)
satisfy \(e<u,\ 3e\le n<b\) (for \(t\ge3\),
\(b-(2a)p=5t+17>0\); the \(t=1\) difference is \(8\)).
The total \(u\)-cost is exactly \(5T=c\). This is a perfect
quadratic-width family, \(b/a^2\to2\), with unbounded \(k\);
it does not rely on taking \(b\) beyond the earlier quartic
width threshold. The proof concerns the actual high-normal
model, not an abstract budget assignment alone.
