# Erdős 1052 — ancestral real cuts, arbitrary odd quotient caps, and quadratic multiplicity cost

2026-12-04 JST. M: elementary paper proof; C: executed integer/rational regression; O: original H2 still open. No formal submission or change of target. Starting ledger blob 5de1fa3b581c1a67bbcb77c0ee4a479ba256cdf5 (previous ledger commit d929fa2c10c531c6d7833b21e25e098f4c4a865a).

## 1. Exact domain and prior research

Assume positive a,e, a finite set P of distinct primes other than 2,5, and
(2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p. (E)
Every ordinary prime has one incoming occurrence, and every ordinary child q|p+1 is smaller than p. Thus the complete descendant forests D2,D5 of the two sources partition P. Each vertex satisfies p+1=2^h_p 5^w_p prod(children), with h_p>=1,w_p>=0. Write F(S)=prod_{p in S}(1+1/p). Exact balance gives F(P)<2 and
H=1+sum_{D5}h_p<=a+1, K=#{p in D5:w_p>0}<=H-1.
With X=v5(2^a+1)+sum_{D2}w_p, the inherited identities are H=1+floor(X log2 5), 1<=X<=e, K<=e-X. See the original [H2](../../Research/legacy/phase9/target_H2.txt).

This work does not assume a bound on M2 or M5, on number of leaves, branching, primes, or multiplicities. Consulted original [paired packet growth](../../Research/2026-12-01/paired-packet-growth/README.md), [local packet charges](../../Research/2026-12-02/local-packet-charge-cap/README.md), [packet child cap](../../Research/2026-12-02/packet-child-cap/README.md), [nested divisibility](../../Research/2026-12-03/Recovered/nested_divisibility/README.md), [persistent core](../../Research/2026-12-03/Recovered/persistent_core/README.md), [primitive radical gap](../primitive-radical-gap-20261204/PROOF.md), [five-source deficit](../supply-and-anchors-20261204/EVEN_SUPPLY.md), [odd root gaps](../odd-root-gap-20261203/README.md), [two-place root cap](../padic-root-cap-20261203/README.md), and previous [all-divisor power charge](../all-divisor-power-charge-20261204/PROOF.md). The prior five-source deficit uses truncation of 5-adic powers to zero and gives e<8X5^X (also a stronger form depending on total number of positive-w vertices). The present proof instead removes the subtract-one terms on the ancestral closure of a high-charge set and uses two successive real rational gaps. The new bound is localized to EVERY odd quotient, not just the full source. Prior lower bounds in terms of divisor count, and M5-dependent quadratic multiplicity costs, are not counted again. Selected relevant originals were checked; not every one of the 1766 historical tracked files was re-reviewed, and no literature-wide priority is asserted. Public problem https://www.erdosproblems.com/1052 remains open; classical sources include Subbarao--Warren (1966), DOI 10.4153/CMB-1966-018-4, and Graham (1989), https://www.fq.math.ca/Scanned/27-5/graham.pdf. No new external analytic theorem is used.

## 2. Ancestral real cut (the main new mechanism)

Let m,n be positive integers, n/m an odd integer >=3, and n|e with e/n odd. The integer Q=(5^n+1)/(5^m+1) is odd, >1, and prime to 5. It divides 5^e+1. Let S be its actual complete ordinary descendant forest, c=sum_S h>=1, k=#{p in S:w_p>0}, and W=sum_S w. The roots of S multiply to Q, by ordinary unique supply.

For any integer T>=1, mark the vertices with w_p>=T and all their ancestors (towards the source roots). Call the marked set U. Its complement is downward closed and has a boundary root set B: original roots outside U, and the unmarked children of marked vertices. Let W_hi=sum_{w>=T} w and W_lo=W-W_hi. Ordinary cancellation on U gives
Q F(U)=A_T 5^W_hi,
A_T=2^(sum_U h) 5^(sum_{p in U,w_p<T} w_p) prod_{p in B}p.
For U empty this is simply A_T=Q. Cancellation on the complement gives prod_B p<=2^(sum_{S\U}h)5^(sum_{S\U}w); hence A_T<=2^c 5^W_lo. If U is nonempty, A_T is even. This identity also follows by replacing the subtraction of 1 by zero at each marked node in the exact tree expressions, not by setting the high powers to zero.

Every marked p is at least as large as a high-w descendant, so p+1>=2*5^T. Since F(U)<2, and 1-prod(1-x)<=sum x for finite x in [0,1],
0<=F(U)-1=F(U)(1-prod_U p/(p+1))< c 5^(-T).
This holds also for U empty.

Put D=n-m, f=Q/5^D=(1+5^-n)/(1+5^-m), V=A_T 5^(W_hi-D)=f F(U), and R=(1+5^-m)^(-1).
We have 5/6<=f<1, V>=5/6. V is a rational number with denominator a power of 5 (after reduction), and its reduced denominator is <=2 A_T: if exponent W_hi-D<0 this follows from V>=5/6, otherwise the denominator is 1.

V is never 1: if U nonempty its reduced numerator is even; otherwise V=f<1. Also V cannot equal R, whose reduced denominator is 5^m+1>1 and coprime to 5. Cross multiplication and the upper bound on A_T give
|V-1| >= 1/(2 A_T) >= 1/(2*2^c*5^W_lo),
|V-R| >= 1/(4 A_T 5^m) >= 1/(4*2^c*5^(W_lo+m)).
On the other hand
|V-1| < 5^-m+c*5^-T,
|V-R| < 5^-n+c*5^-T.
Here the second estimate uses f-R=R*5^-n. Put B0=c+1. For c>=1, 5^B0>4(c+1)2^c (base c=1 is 25>16; ratios increase thereafter). The preceding inequalities imply the two threshold constraints
min(m,T)<B0+W_lo, min(n,T)<m+B0+W_lo. (1)
No count or size bound on the pure vertices is imposed; c enters only as the actual dyadic cost.

## 3. Two-threshold switching lemma and explicit odd quotient bound

List the k positive w-values in nondecreasing order w_1,...,w_k, with multiplicities, and S_i=sum_{j<=i}w_j, S_0=0. At T=w_i, W_lo<=S_(i-1), including ties. At T larger than n and all w, W_lo=S_k. Thus (1) implies
min(m,w_i)<B0+S_(i-1), min(n,w_i)<m+B0+S_(i-1),
m<B0+S_k, n<m+B0+S_k. (2)
Choose the least i0 in {0,...,k} with m<B0+S_i0. For every step j<=i0, m>=B0+S_(j-1), so w_j<B0+S_(j-1). Iteration gives B0+S_i0<=2^i0 B0 and m<B0+S_i0. Starting there, choose the first i1>=i0 with n<m+B0+S_i1. In steps i0<j<=i1, the second inequality of (2) gives w_j<m+B0+S_(j-1). Therefore
n < m+B0+S_i1 <= 2^(i1-i0)(m+B0+S_i0) < 2^(i1+1) B0 <= 2^(k+1) B0.
This proves, for EVERY odd quotient described in section 2,
**n < 2^(k+1)(c+1) <= 4c*2^k.** (3)
No assumption that the quotient itself is prime, a single primitive cyclotomic factor, or a single chain. The first threshold is essential: treating m as a fixed constant at the second threshold alone would lose a factor exponential in k or depend on m. The result applies for arbitrary n/m odd, including composite quotients, and all parities of e.

In particular for each divisor q^j of the odd part of e (q prime), taking m=b*q^(j-1), n=b*q^j with b=2^v2(e) gives (3) using ONLY the actual forest of that prime-power packet Phi_(2q^j)(5^b). For each q|u=e/b, the entire final layer Q=(5^e+1)/(5^(e/q)+1) also satisfies e<4 c_Q 2^k_Q. Thus if e/H diverges, every such final layer requires its OWN number of positive-five-charge vertices to diverge. The previously known global deficit bound alone does not localize this requirement to each quotient. For u=q^j, the top packet itself has this property.

## 4. All divisor chains and a square-root exponential upper bound

Write e=b*u, b a power of 2, u odd>1. Let L=Omega(u), and let q_1,...,q_L be any ordered list of the prime factors of u with multiplicity. Set n_i=b prod_{j<=i}q_j. Each quotient Q_i=(5^n_i+1)/(5^n_(i-1)+1) selects its own complete forest. Their source ordinary factors and all descendants are mutually disjoint, since product_i Q_i=(5^e+1)/(5^b+1) divides the squarefree ordinary part of the actual source. Let c_i,k_i be the charges in (3). In particular sum_i c_i<=H and sum_i k_i<=K. Hence
**sum_{i=1}^L n_i 2^(-k_i) < 4H.** (4)
For Qmax=P^+(u), the last l levels have n_{L-j}>=e/Qmax^j, j=0,...,l-1. AM-GM applied to (4) gives for all 1<=l<=L the exact integer-power inequality
l^l e^l < (4H)^l 2^K Qmax^[l(l-1)/2]. (5)
This also permits individual optimization of l, using no estimates on distribution of the q_j.

For the simpler closed form suppose b<=4H (in particular 8 does not divide e, as in H2). If e<=4H the claimed estimate is trivial. Otherwise let A=log2(e/(4H))>0, B=log2 Qmax>0, l=ceil(A/B). As e=b*u<=b*Qmax^L and b<=4H, l<=L. For j=0,...,l-1, (3) implies k_{L-j}>A-jB>0. Summing, the left Riemann sum of the positive decreasing linear function A-Bx bounds its integral:
K > l A-B*l(l-1)/2 >= integral_0^(A/B)(A-Bx) dx=A^2/(2B).
Therefore, for the full H2 range,
**e <= 4H * 2^sqrt(2K log2 Qmax).** (6)
Also e<=4(a+1)2^sqrt(2(a+1)log2 Qmax); and H=1+floor(X log2 5) may be inserted instead. If b>4H, the chain estimate (5) still holds; (6) is not asserted without the stated b<=4H condition.

For a stronger count using the actual exponent factors, order the q_i decreasingly. If r_1<=...<=r_L is their increasing order, and A=log2(e/(4H)), then
K >= sum_{j=0}^{L-1} max(0,A-sum_{i=1}^j log2 r_i),
strict when the sum is positive. (7)
Unlike a bound using only the largest prime, (7) still measures repeated small prime factors in the presence of one very large exponent prime.

## 5. Quadratic multiplicity cost, relative caps, and scope

For e>=256, (6), K<=H, and b<=4H imply
**H >= (log2 e)^2/(32 log2 Qmax).** (8)
Indeed if H<=sqrt(e), then A>=log2(e)/2-2>=log2(e)/4 and (6) gives (8). Otherwise sqrt(e)>= (log2 e)^2/(32 log2 Qmax) for e>=256: with x=log2 e>=8, 2^(x/2)>=x^2/32 (at 8 and increasing ratio thereafter). In particular if Qmax is bounded, H=Omega((log e)^2); if Qmax<=(log e)^C for a fixed C>0, H=Omega((log e)^2/log log e), without any assumption on M5.

For e=b*q^j, b<=4, q an odd prime (even allowed to vary), as j tends to infinity one has
**liminf H/(j^2 log2 q) >= 1/2.** (9)
Proof: a subsequence with H/(j^2 log2 q) bounded has log2(4H)/(j log2 q)->0 uniformly q>=3; this follows directly from log2(4H)=O(1+log2 j+log2 log2 q). Equation (6) gives H>=K>A^2/(2 log2 q) on this subsequence eventually, establishing (9); if no such subsequence the liminf is infinite. Thus fixed-prime-power multiplicity costs are quadratic rather than the previous generic divisor-count power ~j^1.06866. No claim that these sequences exist.

More generally for each q^j||u, use only the prime-power packets indexed by q,q^2,...,q^j, with total charges H_q and K_q (not including the base). Their level endpoints are b*q^i. With b<=4, H_q>=1, and the same argument gives
b*q^j <= 4 H_q 2^sqrt(2K_q log2 q).
As all these prime-power branches are disjoint, sum H_q<=H and sum K_q<=K. Let r=omega(u). Multiplying the individual inequalities after dividing out b and applying AM-GM and Cauchy-Schwarz yields
**log2 u <= r log2(4H/(br)) + sqrt(2K log2 rad(u)).** (10)
Also individually j <= log_q(4H_q/b)+sqrt(2K_q/log2 q). For an integer-only form of (8), with A0=max(0,floor(log2(e/(4H)))) and B0=ceil(log2 Qmax), one has A0^2<=2K B0. No irrational computation is required to use that weaker test.

All conclusions are necessary relative bounds. Absolute boundedness of a,e,H,K,Qmax is NOT proved. In particular (6) does not exclude e and H comparable and simultaneously growing, or a large prime exponent with few divisors and large local k. Original H2 and original Erdős 1052 remain open. Next use local quotient constraints jointly with exact binary forest budgets, especially where e/X is bounded and neither relative growth constraint alone is contradictory.

## 6. Verification

Run python audit.py (Python standard library plus SymPy for searching and checking small factor decompositions). Two actual local runs produced byte-identical verification.json. Counts: 2200 synthetic forests with 17951 cut identity checks (algebraic coefficient evaluated both via boundary product and direct recursive removal of subtraction); 32 small true-integer quotient closures checked, 30 collisions and 2 internally admissible quotients, 4 cut checks on the latter. These two quotients are not full solutions of E. Also 231 composite-label grouped closures of exact quotient integers (228 with positive w), 1029 cut checks; these are explicitly synthetic, not prime-forest witnesses. 45000 switching trials, 6 compatible, plus 6762 deliberately constructed compatible cases; 7087 exact chain-product checks and 2600 conservative integer log-square checks. Tests do not prove the universal theorem, which is the argument above. Code SHA256 e5d4358227174d6d9d7027d723f23559691a5c666720947f77bbe2447c9dac3f, Git blob e01d0f383bd48f6de1ab59942c4583a6adb58761. JSON SHA256 6aea722a1381b5ed23aa7cf76b7f74e56abb0b86f0de3dfde32db6fdedceba9e, Git blob 6a3d8e4eceaf943c84b4910adfcfb23b4150c1d2. Local Lean/lake unavailable (command -v both unsuccessful); no new kernel check or axiom audit. No official submission or change of assignment.
