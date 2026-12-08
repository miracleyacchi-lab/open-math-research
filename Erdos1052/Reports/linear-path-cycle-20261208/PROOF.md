# Linear cycle bounds for arbitrary-length high paths (2026-12-08 JST)

Status M/C/O. Exact assigned H2 unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2; declaration blob b9ea54b770ec502f2dc5884bfa3e4178546b9985 read at Reports/prime-source-continuation-20261207/TARGET_H2.txt. Both e parities, every literal H2 filter retained. Start ledger 6819e5456c7ae75bbaeff97e0d273a57b499854c (1,472,483 characters) fetched, headings and targeted overlap reviewed; exact previous boundary-allocation-rank proof blob 93db8139f43ccc6bc6039a33ec87494266bdd419 read, source pointer/workflow/verification read. Not an independent reproof of the entire archive or a worldwide priority claim. New proof replaces the general determinant estimate for a SINGLE high path by a graph cycle estimate linear in its length, and uses a classical p-adic logarithm bound to handle growing path length.

## 1. Setting and exact path identity

Let beta>=2 be an integer (actual beta=2 or 5), g>=1, x=beta^g. P,Q in Z[X], P(0)=0, Q(0)>0 and Q(z)>0 for every real z>0. Let r>=1 be ARBITRARY, m_i=b_i beta^h_i with b_i positive integers, h_i>=0, C positive integer. The labels f_i satisfy f_i=m_i f_(i+1)-1 (i<r), f_r=m_r-1 and are positive at the given x. Assume Q(x)=C f_1 and P(x)=C prod_i m_i. This is the actual high cut U if U is a single path, m_i is the smooth row multiplier times product A_i of low children, C=gcd(Q(x),P(x)). In actual complete source forests these identities follow from unique ordinary supply and the telescope. No bound on r, degrees, low forest complexity, or m_i assumed. Here P denotes a polynomial, not the ordinary prime set.

Define H_j=sum_(i<=j) h_i, M_j=prod_(i<=j)m_i, M_0=1, H_0=0. Expansion of the path gives f_1=M_r-sum_(j=0)^(r-1)M_j; hence D(x):=P(x)-Q(x)=C sum_(j=0)^(r-1) M_j.

Choose ANY exceptional row s in {1,...,r}. Write B=prod_(i!=s)b_i, b_[1,j]=prod_(i<=j)b_i for j<s, and b_[j+1,r]=prod_(i>j)b_i for j>=s (these divide B). For j<s introduce u_j=H_j, for s<=j<r introduce u_j=H_j-H_r; u_0=0. Set y_j=beta^u_j, y_0=y_r=1. The exact Laurent identity after eliminating m_s is

B(P(z)-Q(z))-BC sum_(j=0)^(s-1) b_[1,j] y_j
 - P(z) sum_(j=s)^(r-1) (B/b_[j+1,r]) y_j = 0       (1)

at z=x. All terms have the form integer coefficient times z^k y_j, only ONE endpoint variable, even when r grows. An upper bound for the sum of absolute coefficients (before combining terms) is
N=B^2 [(r+1)||P||_1+||Q||_1+r C].
Set J=1+ceil(log_beta N).

## 2. Linear cycle lemma (elementary)

**Theorem.** For every identity in Section1, for EVERY exceptional row s,
g <= r(J-1) <= r J.                          (2)

Proof: sort the nonzero monomials of (1) by their integer exponents k g+u_j at the actual point, and separate adjacent exponents whose gap >=J. Even if some exponents are negative, shift all by the same integer before the following divisibility argument. Every cluster sums to zero: its smallest cluster sum is divisible by beta^(the next cluster's smallest exponent), while its absolute value is at most N beta^(its largest exponent) < beta^(that next exponent); iterate. For adjacent terms within each cluster, with indices (k,i),(l,j), record the directed edge i->j, label l-k, gap delta in {0,...,J-1}. The relation (l-k)g+u_j-u_i=delta is exact. The graph has r vertices (including vertex0), parallel edges and loops allowed.

If every graph cycle had signed label sum zero, assign integer potentials d_j with (l-k)+d_j-d_i=0 on every edge, and d_0=0 (choose base independently on each connected component). Then along z=x t, y_j(t)=beta^u_j t^d_j, t>0, all monomials within each cluster have equal t-power. Therefore (1) holds identically. Set y_0=y_r=1. Reconstruct all nonexceptional m_i(t)=b_i y_i(t)/y_(i-1)(t) for i<s or i>s. Set m_s(t)=P(z)/(C prod_(i!=s)m_i(t)); continuous on t>0, no singular denominator. This reconstructs the prefix products used in (1), because for j<s, M_j=b_[1,j]y_j, and for j>=s, M_j=(P(z)/C)y_j/b_[j+1,r]. The reconstructed root f_1(t) equals Q(z)/C and is strictly positive. All labels positive at t=1, and no label can have a zero on (0,1]: a zero of f_i for i>1 forces f_(i-1)=-1 there, hence a zero of f_(i-1) between it and1 by continuity. Iterate to the root, contradiction. Thus every label positive on (0,1]. The telescope gives P(z)/Q(z)=prod_i(1+1/f_i(t))>1, contrary to P(0)/Q(0)=0 as t->0+.

So a cycle with nonzero signed label sum exists. More precisely take a spanning tree in each component; at least one non-tree edge has nonzero label defect against the tree path (including loops). Its fundamental cycle has length <=r. Summing the signed exact relations around that cycle gives integer K!=0 with K g=sum signed delta. Thus g<=r(J-1). No determinant, no dependence on polynomial degrees in the multiplying r, no bounded-path-length hypothesis. This proof works also if h_i=0. It is a strict improvement over the generic Hadamard bound 2^(r-1) r^(r/2) J for r growing, but applies only to a single path.

## 3. Classical effective logarithmic cross-valuation bound

For any FIXED nonzero P in Z[X] and distinct primes beta,gamma, for g>=1 with P(beta^g)!=0,
v_gamma(P(beta^g)) <= K_P log(2+g)
for an effectively computable constant depending on P,beta,gamma. Proof: factor P over algebraic numbers and choose one extension of the gamma-adic valuation to the splitting field. Root zero contributes valuation0; roots alpha with nonzero gamma valuation contribute min(0,v_gamma(alpha)), fixed by ultrametricity. For each unit root alpha, write beta^g-alpha=alpha(beta^g alpha^-1-1). Apply Kunrui Yu, p-adic logarithmic forms and group varieties II, Acta Arith. 89 (1999), 337-378, Theorem1 p338, with two fixed gamma-adic units beta,alpha^-1 and integer exponents g,1. Enlarge the fixed number field by zeta_3 if gamma=2, and by zeta_4 if required for gamma>2, as in condition (1.2). Nonzero expression since P(beta^g)!=0. Normalize ord_P by ramification index. The height factors and field constants are fixed; log B=O(log(2+g)). Sum over roots with multiplicities and leading coefficient. This is a classical consequence, not a new logarithmic-form estimate. Primary text pp337-338 and screenshot p338 verified: https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8944.pdf .

## 4. Consequence for actual five-source truncations, WITHOUT a bounded v2(P) premise

Now beta=5,gamma=2, Q,P fixed coprime in Q[X] and satisfying Section1. For a primitive Q=Phi_(2K) with K fixed odd and a proper leading truncation P this coprimality is automatic. Integer Bezout gives C<=D_0, a fixed constant. Write b_i=2^w_i A_i with w_i=v2(f_i+1)>=1 and A_i the ordinary low-child product. By exact P(x)=C prod m_i, r<=sum w_i<=v2(P(5^g))<=K_P log(2+g). This bound holds for all high forests, but the following bound is for paths.

Since J-1=ceil log_5 N <=2 log_5 B+log_5 L+1, L=(r+1)||P||+||Q||+rD_0, (2) implies for EVERY s
log_5 prod_(i!=s) A_i >= g/(2r) - (log_5 L+1)/2 - (sum_i w_i)log_5 2.  (3)
For fixed P,Q this is >= c g/log(2+g) for sufficiently large g with an effective c>0 (decrease c to absorb O(log g)). In particular any matching path must have r>=2 for large g. Choose s with largest A_s. Since the remaining product is <=A_(2)^(r-1), the second-largest boundary-row product satisfies
log_5 A_(2) >= c' g/(log(2+g))^2.
These constants can be made effective by using Yu and Bezout, and the graph bound is exact. No reliance on a fixed upper bound on r or v2(P(5^g)). If all ordinary boundary mass except one row has log size o(g/log g), such matches cannot persist. For example if the ordinary part of P(5^g) is one prime times a cofactor of size g^D for fixed D, no divergent matching path. The same conclusion if all but one A_i=1. The ordinary part of C is bounded; the cofactor condition bounds the product excluding the row containing the big prime (or any row if it belongs to C). This eliminates concentrated long paths but not dispersed paths.

For binary orientation beta=2, gamma=5, the same exact (2) and (3) with 2,5 exchanged hold, with no assumption of a bound on r. Fixed e bounds total w, but does NOT bound r by cross charge, as w may be zero. Thus we cannot substitute r=O(log g) there. For actual fixed-polynomial deficient cuts at scale t>d/2 (d=deg Q), inherited high-path geometry applies; inherited p-adic Subspace Theorem gives exact truncation only under its fixed-polynomial and fixed-scale hypotheses. We have not proved every such truncation has concentrated ordinary boundary mass, nor ruled out arbitrary branching, or moving K, or fixed-e a-divergence. No global H2 bound, no proof of #1052, no completion percentage increase.

## 5. Verification and sources

audit.mjs commit 84aeb61d7fb91151f34b6ccf288ea08f63708999, blob 4fd96a0f2dfe574faec79330cd6da04b6a6970e6, exact readback. Two deterministic V8 BigInt runs matched: 320 synthetic paths, max length24, 10 genuine source paths from three known E outside H2 (with artificial P,Q for algebraic tests), 4754 exceptional-row tests, 4754 zero-cluster controls, 93258 adjacent edges, 4754 exact nonzero-cycle witnesses and bounds. Polynomial choices in these tests are artificial, NOT genuine leading truncations, and finite tests do not establish the proof or Yu theorem. No Lean/kernel/official-checker run. Classical sources checked via current indexed excerpts: Subbarao-Warren 1966 DOI 10.4153/CMB-1966-018-4; Wall 1975 DOI 10.4153/CMB-1975-021-9; Graham 1989 https://www.fq.math.ca/Scanned/27-5/graham.pdf (squarefree odd part only); prior comprehensive literature audit retained. Public problem https://www.erdosproblems.com/1052 lists OPEN. No official submission, old repository modification, lease/assignment or automation change.
