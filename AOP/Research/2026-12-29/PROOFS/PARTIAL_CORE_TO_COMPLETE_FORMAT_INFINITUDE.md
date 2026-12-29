# Convert any established partial weighted core witness into infinitely many complete AOP format proofs

A symbolic corollary of the general rectangular core partial relation packing/repair and the symbolic arbitrary-h normal-position theorems. It upgrades fixed-rank partial e witnesses to complete all-rank format families, without asserting all formats. Characteristic zero. Pending independent audit.

## 1. Hypotheses and adjustable large formats

Fix full base core dimensions c,n,2, with c,n≥2, h=(c−1)(n−1)≥6, q0=cn, S0=c+n−1. Suppose its partial e-slot column-full witness exists using exactly ceil(e q0/h) active labels, for some 1≤e<h. This is provided by the first-order or second-order geometric repair in the families established in the corresponding notes, as well as the earlier coarse/primal tests. Its full h-slot ordinary square was proved generally for the full rectangular core. The arbitrary h-tail singular extension preserves both full square and partial e-slot witness under any distribution of hL additional base dimensions, for any nonnegative integer L. Thus for every enlarged base with S=S0+hL, q=S+h=q0+hL, the rank r=N−q has expected dimension on column-full room side hr≥ell q whenever ell=r−d≡e mod h (full h-slot groups plus the partial witness). Here N is the enlarged product of the base vector dimensions and d the last vector dimension.

Choose arbitrarily large positive integers L satisfying q−1 divisible by h−1. This is possible in the progression L≡1−q0 mod(h−1), since h≡1 mod(h−1). Distribute the hL additional coordinates between the first and third factors: base dimensions (c+x, n, 2+hL−x) for an integer x in [0,hL]. Their sum-minus-axis-count is always S, and product

N(x)=n(c+x)(2+hL−x).

We will choose x so that ell=floor(h r/q) has remainder exactly e modulo h.

## 2. Elementary quadratic residue interval hitting, no number-theoretic assumption

Modulo q=q0+hL, the product N(x) equals the integer polynomial

f(x)=n(c+x)(2−q0−x).

Since q>0 integer, g(x)=f(x)+q x has the same residue. Its leading coefficient is −n and its real maximizing vertex is

x0=(q+n(2−q0−c))/(2n).

As L→∞, x0=q/(2n)+O(1), so for sufficiently large L it is positive and strictly inside [0,hL=q−q0], with distance from each endpoint proportional to q. Let u=ceil(x0) and M=ceil(2 sqrt(q/n)). The integer segment u,u+1,...,u+M lies in [0,hL] for all sufficiently large L. Along it g is decreasing. Writing g(x)=g(x0)−n(x−x0)^2 gives

g(u)−g(u+M) = n(M²+2M(u−x0)) ≥ n M² ≥4q.

The maximum consecutive drop on that segment is ≤ n(2M+1) (using 0≤u−x0<1 and step index≤M−1). For sufficiently large L this is strictly less than q/h because n,h fixed and M=O(sqrt q).

Consequently this descending integer sequence must hit a residue in the desired real half-open interval [e q/h,(e+1)q/h) modulo q. To justify, choose an integer translate by q of that interval entirely within the real segment covered by g(u+M) through g(u), possible since covered length ≥4q. The sequence moves monotonically from above the interval to below; its first value strictly below the upper endpoint cannot already be below the lower endpoint because the drop is strictly less than the interval length. If an endpoint equality occurs, use the first value strictly below the upper endpoint, which still lies above the lower endpoint by the same strict inequality. This proves existence of at least one integer x in the allowed segment with the desired residue, uniformly for all sufficiently large L in the progression. No distribution claim about quadratic residues, unproved density theorem, or numerical search is used.

Fix such x. Let r=N(x)−q. Since r mod q=N(x) mod q, the chosen interval implies

ell=floor(h r/q)≡e (mod h).

As L grows, x~q/(2n) while hL−x~q(1−1/(2n)); hence N(x) grows quadratically in q and r grows quadratically too. Thus 0<ell<r and d=r−ell>h for all sufficiently large L. Also the base dimensions are positive and contain the intended core, so the singular tail extension hypotheses hold; no requirement to keep them sorted for secant dimension (axes may be permuted).

## 3. Both actual critical ranks and all secants

At rank r and chosen d, affine tangent room equals

N d−r(d+S)=h r−ell q.

Because ell was the integer floor of h r/q, this belongs to [0,q−1]. The lower/subabundant critical-rank side is therefore valid, and the exact relation remainder e gives expected rank at r from the assumed partial witness, its arbitrary-tail extensions, and grouping.

At next rank r+1, room decreases by d+S. Since q=S+h and d>h, we have d+S>q, so the next rank is strictly superabundant. Therefore r is exactly the floor critical rank of the enlarged complete Segre (if its room is zero, r is the perfect rank). The next rank r+1 equals R_{h−1}=N−S−(h−1). Our choice of L gives S+h−1=q−1 divisible by h−1. The independently established symbolic arbitrary-layer generic conormal position theorem, including its h=5,6 extension, applies at h−1 because h−1≥5 and h−1≤2S−5 for large L. When its quotient dimension S+h−1 is divisible by h−1, pure grouping covers every relation dimension and yields expected rank at R_{h−1} for EVERY positive d, without a mixed remainder obligation. Thus the next critical upper side is proved for this same d.

Since the rank-r generic tangent sum is independent and the rank-(r+1) generic tangent sum fills the ambient space, monotonic deletion/addition of tangent summands gives expected dimension at every rank of the complete format. This is an actual all-rank AOP-format theorem, not merely a fixed-rank statement. Increasing L through its infinite progression yields infinitely many such formats (unbounded base dimensions/product), each with a constructed d. For the first-order family c=4,n=3m+1,m≥4,e=n or the second-order families c≥4,2≤j≤c−2,m≥c with their specified e, this combines the verified geometric partial witness with an adjacent pure grouping theorem. It does not settle all d for a fixed base or all AOP formats.