# Common-order spacing and effective mixed-leaf bounds (Erdos 1052, 2026-12-14 JST)

**M:** paper proof. **C:** executed finite arithmetic regression. **O:** original H2 remains open. Exact official target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` and its four open children inspected at https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Public original problem https://www.erdosproblems.com/1052 remains open. The exact equation below is weaker than the official hypotheses; the results apply to both e parities and the sibling 8|e. Latest ledger readback: blob `52280f81e9738e7ec1e5596302f99000930317f7` (6070 lines). Targeted search, not archive-wide independent reproof or a worldwide priority claim.

## 0. Setup and attribution

Use exact single-five balance

`(2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P}p`,

where a,e>=1 and P is a finite set of distinct odd primes other than 5. Unique ordinary-prime supply partitions P into two forests F2,F5 rooted at ordinary prime divisors of 2^a+1 and 5^e+1. For a row p write `p+1=2^h 5^w J`, where J is the product of ordinary children. Write `X=v5(2^a+1)+sum_F2 w`, `Y=sum_F5 h`, `WN=sum_{nonroot F5} w`, `S=X+WN`. Valuations and telescoping give `Y=floor(X log_2 5)`, `Y log_5 2<X`, `1<=S<=e`. Let R consist of five-source true roots with w>0 and at least one ordinary child, r=|R|; let WL be sum of w over positively charged five-source true leaves. Thus `W=sum_R w=e-S-WL`.

Previous [order-weighted root-charge report](../order-weighted-root-charge-20261214/PROOF.md), commit 99ad198d4b1a61b969a09604689d250d789e654e, was audited against [mixed-leaf-bound](../mixed-leaf-bound-20261203/README.md), [root-charge-budget](../root-charge-budget-20261203/README.md), and [root-coefficient-mass](../root-coefficient-mass-20261209/PROOF.md). In particular, the local square-root lemma was already recorded on Dec 3; it is inherited, not newly discovered. New increments here: elementary all-parity O(e/log e) true mixed-leaf charge bound by common lcm modulus, an improved asymptotic coefficient by variance/spacing, and common-order root-count inequality for both sources. No reliance on the previous report's finite regression claims. BCZ 2003 (DOI 10.1007/s00209-002-0449-z) supplies a prior ineffective o(e) estimate but is not needed here. Maciejewski arXiv:2605.20475 (2026) is a bounded-box study, not a finiteness proof; the external working report https://www.erdosproblemaday.com/report/1052 flags a gap in its Higgs-prime reduction, so that reduction is not used.

For completeness the inherited local lemma: if `m=A*q^w-1 | q^N+1`, q>=3,A>=2,w,N>=1 integers, then `w^2<=N log_q A`. Write N=kw+v, 0<=v<w; w<=N by size and m divides `q^v+A^k`. If `A^k<q^w`, then `0<q^v+A^k<2q^w-1<=m`, impossible.

For any positively five-charged true root, h=1: h>=2 gives p=3 mod4,p=-1 mod5, hence (5/p)=1 and ord_p(5) odd, impossible. For `nu=ord_p(5)/2` one has `nu|e`, `e/nu` odd and `2nu|p-1`. Consequently `nu|J*5^w-1`. For R, disjoint descendant budgets give `sum_R log_5(2J)<=Y log_5 2+WN<S`; in particular `sum_R log_5 J<=S`. This follows by telescoping each complete child subtree: root label times abundance equals product of its 2/5 contributions; abundance is >1. Thus

`sum_R w^2/nu <= S`, `W^2<=S sum_R nu<=S e r`, `sum_R w^2<=e S`. (0)

The values J in R are pairwise coprime, distinct and >=3 because the nonempty child sets are disjoint. Any m of them have product at least m!.

## 1. Elementary effective leaf bound

For a positive true leaf, `p=2*5^w-1`, w is even (odd w makes p a multiple of 3 and p>3). Its half-order nu obeys `nu|e`, `nu|5^w-1`, and by the local lemma `w^2<=nu log_5 2`. Distinct leaves have distinct w.

Let `L(D)=lcm(1,...,D)`. For any positive integer m, `L(2m)|L(m)*binom(2m,m)`: for each prime whose largest power increases, exactly one new power lies in (m,2m], and Legendre's factorial valuation gives at least one contribution to the binomial coefficient. Iterating for dyadic D proves `L(D)<=2^(2D-2)`.

For e>=16 choose D the largest dyadic integer <= `(log_2 e)/4`. Then `(log_2 e)/8<D<=(log_2 e)/4`. Set `G=e/gcd(e,L(D))>=sqrt(e)`; every divisor nu of e with e/nu<=D is a multiple of G, since e/nu divides L(D) and e. Thus all high-order leaf exponents w are multiples of `d=ord_G(5)>=(log_5 e)/2`, unless 5|G, when no such leaf exists. They are distinct and <=sqrt(e log_5 2), so their sum is <=`e log_5 2/d<=2e/log_2 e`: if there are at most n possible positive multiples of d, `d*n(n+1)/2<=d*n^2` for n>=1.

Low-order leaf exponents are distinct even numbers with `w^2<e log_5 2/D`. Their sum is <=`e log_5 2/(2D)<4e log_5 2/log_2 e`. Combining, because log_5 2<1/2,

**`WL<4e/log_2 e` for every e>=16.** (1)

No UPN hypothesis needed for (1), only the specified prime divisors. In particular the estimate is effective and both parities work. For any fixed odd prime q, the same proof gives `WL <= (2+8 log_q 2)e/log_2 e` for primes `2q^w-1|q^e+1` with arbitrary distinct positive w, using no even-w premise. The q version also gives o(e). The precise constant for q=5 above uses the even-w restriction.

## 2. Congruence spacing, both sources

General modulus G>1, pairs (w_i,B_i), w_i>=0, B_i positive and coprime to 5, distinct values `2 B_i 5^w_i-1`, satisfying `G|B_i*5^w_i-1`. For those with B_i<G, if there are two, 5 is invertible mod G (if 5|G, positive w impossible and w=0 forces B_i=1, leaving only one such pair). Their w_i are distinct. For w_j>w_i, the congruence `B_j*5^(w_j-w_i)=B_i mod G` implies

`B_j*5^(w_j-w_i)>=G`. (2)

Otherwise equality as positive integers below G would contradict gcd(B_i,5)=1. Thus any m of these pairs in an interval of w-length U satisfy

`m log_5 G <= U + sum_{interval} log_5 B_i + log_5 G`. (3)

For either source beta=2 or 5, n=a or e, nu=ord_p(beta)/2, `nu|n`; write `B=(p+1)/(2*5^w)=2^(h-1)J`. Then `nu|B*5^w-1`. Choose any D>=1, `G=n/gcd(n,L(D))>1`. All true roots with n/nu<=D satisfy the common congruence. Let r_H count them, `C_H=sum log_5 B`, `W_H=sum w`, `g=log_5 G`. Split into k small B<G and b large B>=G; let C_g,C_b denote their contributions. Order small pairs by w and sum the adjacent spacing: `w_i>=max(0,(i-1)g-C_g)`. Summing and lower-bounding by the integral of the increasing piecewise linear function gives `W_H >= (g/2)*(k-1-C_g/g)_+^2`. Also b<=C_b/g. Therefore

**`r_H <= 1+C_H/g+sqrt(2 W_H/g)`.** (4)

Valid with zero or positive charges and any multiplicity of B, because pairs and actual root labels are distinct. For the binary source `W_H<=X` and `C_H=sum log_5(2^(h-1)J)`, with h<=2 (quadratic character of 2). No leaf/depth/branch or root-number restriction. This is a new constraint on binary high-order roots, not a proof of uniform a.

## 3. Improved asymptotic coefficient by variance

For every sequence of exact single-five solutions with e->infinity we prove

**`liminf S^2/(e log_5 e) >= 1/4 + 1/(2 sqrt(3))`.** (5)

Write l=log_5 e. It suffices to consider a subsequence with `S/sqrt(e*l)->C<sqrt(1/4+1/(2 sqrt(3)))`; then S=O(sqrt(e*l))=o(e), and by (1), W/e->1. From (0), `r>=W^2/(e S)`, hence `r >> sqrt(e/l)` (since S=O(sqrt(e*l))). The factorial cost gives `S>=log_5(r!) >= (1/2-o(1))*r*l`. Consequently C>=1/sqrt(2); along a further subsequence `r/sqrt(e/l)->t`, with `1/C<=t<=2C`. In particular `r` is Theta(sqrt(e/l)). Uniformly for any m<=r, using `ln(m!)>=m ln(m)-m`, `m ln(m/r)>=-r/exp(1)` and `log_5 r=l/2+O(log l)`, we have

`log_5(m!)>=m*l/2-o(r*l)`. (6)

Select D dyadic tending to infinity with D<=sqrt(log_2 e) maximal, and `G=e/gcd(e,L(D))`. Then `g=log_5 G=(1-o(1))*l`. Let H be the set of roots in R with e/nu<=D, H its cardinality (context distinguishes); from (0), since other nu<e/D,

`H >= W^2/(e S)-r/D`. (7)

In particular H grows, so 5 does not divide G. Every root in H satisfies the congruence with B=J. Let b count those H roots with J>=G; the remaining H-b are good. For any real interval of w-length 2z, let I consist of the m good roots within it. By (3), `m*g<=2z+sum_I log_5 J+g`. Outside I, the b large H roots cost at least b*g, and the remaining r-m-b roots cost at least `(r-m-b)*l/2-o(r*l)` by (6). Since total log_5 J<=S,

`(m+b)*(g-l/2) <= 2z+S-r*l/2+g+o(r*l)`.

Hence uniformly for z=O(r*l),

`m+b<=4z/l+2S/l-r+o(r)`.

For mu=W/r, apply to interval [mu-z,mu+z]. The number of all R roots outside it is at least `H-b-m`, and hence at least

`W^2/(e S)+r-2S/l-4z/l-o(r)`.

Let `A=t+1/C-2C>0` (because C<1 and t>=1/C). For any epsilon>0 sufficiently small, the last lower bound is >= `(A-epsilon)*sqrt(e/l)-4z/l` for all 0<=z<=(A-epsilon)*sqrt(e*l)/4 and sufficiently large e. Integrate the counting identity for variance:

`V=sum_R (w-mu)^2 = integral_0^infinity 2z * #{i:|w_i-mu|>z} dz`.

The positive triangular bound gives `liminf V/(e*sqrt(e*l))>=A^3/48`. Since (0) implies `e S>=sum w^2=W^2/r+V`, we obtain

`C>=1/t+(t+1/C-2C)^3/48`. (8)

For d=2C-1/C>=0, f(t)=1/t+(t-d)^3/48. On `[1/C,2C]` we have t-d>0 and t(t-d)<=2. Therefore f'(t)=-1/t^2+(t-d)^2/16<0. Evaluating at t=2C gives

`C>=1/(2C)+1/(48 C^3)`, equivalently `C^4-C^2/2-1/48>=0`.

This contradicts the assumed C. Thus (5) holds. Equivalently, since S<=e and the large S/sqrt(e*l) regime makes e log_5 S/S^2 vanish,

**`limsup e log_5 S/S^2 <= 4 sqrt(3)-6 = 0.928203...`**

and

**`WN >= (sqrt(1/4+1/(2 sqrt(3)))-o(1))*sqrt(e log_5 e)-X`.**

The coefficient sqrt(1/4+1/(2 sqrt(3))) is approximately 0.733945, compared with the prior 1/sqrt(2). No Subspace Theorem is used; all errors arise from elementary estimates. For each fixed odd prime q as sole repeated odd prime, replace 5 by q, use reciprocity for h=1 on positive q-charged true roots and the q version of (1). The same asymptotic proof applies with log_q e. For several repeated odd bases the spacing inequality applies to individual suitable q-adic root representations, but the factorial-budget/leaf estimate in (5) is not asserted for arbitrary foreign-hub supplies.

## 4. Verification and limits

`check.py` is a standard-library exact-integer/Fraction regression. Two actual local runs produced identical `check.log`. 256 lcm controls, 80,817 necessary leaf profiles (1,158 admissible), 4,985 exact aggregate upper-bound checks, 12,000 actual small-prime leaf divisibility checks (13 hits), 319 residue profiles, 363,842 spacing pairs, 112,812 interval products, 319 variance identities, 3 known exact single-five UPN balances. Synthetic congruence profiles are not claimed prime or solutions; finite tests do not prove the asymptotic theorem. SHA256 check.py `1596ac5d97424ce44ac3c116fb3068a4ecde08fbc0c699383b61bad46f4a5333`, check.log `38bd9751431093cc7d28fddf303fd11857aa2bb503d8a34e12f11154907b77ec`.

No Lean/kernel/axiom audit, official checker or submission. No absolute upper bound on a,e,X,L,K or unrestricted fixed-e finiteness. The condition S=O(sqrt(e log e)) is not assumed in the theorem; it selects only a potential violating subsequence, while larger S automatically satisfies (5). New coefficient does not rule out S growing proportionally to e, nor fixed e with a unbounded. In particular none of the official open nodes is closed. Targeted prior review only.
