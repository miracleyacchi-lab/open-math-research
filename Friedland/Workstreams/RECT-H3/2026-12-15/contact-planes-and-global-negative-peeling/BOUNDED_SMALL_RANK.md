# Complete bounded-branch exclusion for slice rank \(k\le7\)

The established bounded rank-\(\le3\) exclusion is used unchanged. Let \(4\le k\le7\) and suppose a bounded generic obstruction exists. From the prior bounded saturation and shadow-gain theorems, write \(p=c<d,\ c<L\); \(d\) is the dimension of the swept pair annihilator, and \(K=k(k+1)/2\). Thus \(k+1\le a\le b<c<d\le K\). Also \(r\le k(L-k)\) by the ordinary rank incidence in the quotient by the selected pair tangent.

Split into the two support cases of [bounded saturation](../non-equality-routing-and-bounded-obstructions/BOUNDED_SATURATION.md). In the ordinary case \(d\le K-k+1\); in the exceptional case \(d\le K\) and the right-hand side gains the compressed-support discount. The [shadow-gain theorem](../non-equality-routing-and-bounded-obstructions/BOUNDED_GAIN.md) gives, with \(\lambda=(2k+1)/3\),
\[
 2kr+\max(1,cd-rk)\le B+(c-\lambda)d-\frac{d(K-d)}{3(k+3)},
\]
where \(B=K(a+b-\lambda)\), or \(B=K(a+b-\lambda)-(K-k-1)(a+b-2k-2)\) in the exceptional case.
These are necessary, not sufficient. Enumerate **all** candidates with these hypotheses, comparing after multiplying by \(3(k+3)\) using exact integers. There are 58 distinct formats. Each has a full literal-rank certificate modulo 1009 using the original genuine factor Jacobian, with seed 1. Modular radial elimination is exact and a nonzero full minor lifts to characteristic zero. See [source](check-bounded-small.js) and [log](bounded-small.log). The outer box for larger \(k\) is not exhausted here.
