# Simultaneous polynomial allocation, path cycles, and forced irreducible-value splitting (2026-12-08 JST)

Status M/C/O. Exact assigned target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 remains unchanged, declaration blob b9ea54b770ec502f2dc5884bfa3e4178546b9985 (both e parities and all filters). Start ledger 081bc77da52461dd40a375ecc66a58f6c557ff60, 1,502,269 characters fetched in full; targeted review of boundary-allocation-rank, linear-path-cycle, antichain-scale-rank, frontier-factor-arrival, monic-boundary-charge, quantitative-frontier-lifting and historical overlap. This strengthens the bounded-high-size simultaneous allocation result by handling unbounded lengths and, at fixed positive high scale, unbounded branching/depth. No archive-wide independent reproof or worldwide priority claim. Previous cluster separation, graph-cycle and positive-real deformation mechanisms are inherited; the new combination is simultaneous polynomial allocation with polynomial-in-r constants, and the quantitative splitting bound for an INDIVIDUAL irreducible polynomial value, not just the whole frontier.

## 1. Algebraic setting

Let beta>=2 integer, g>=1 integer, x=beta^g. Let P,Q be fixed integer polynomials, P monic of degree d>=1, P(0)=0,Q(0)>0,Q(z)>0 for real z>0. Write q=deg Q. Let U be a nonempty finite rooted forest with r vertices, positive real labels f_v at the actual point, and multipliers
 m_v=(u_v/v_v) G_v(x) beta^h_v>0,
where u_v,v_v positive integers, h_v>=0 integer, G_v monic integer polynomial (constant1 permitted). Require
 f_v=m_v prod_(children w) f_w-1,
 P(x)=C prod_(v in U)m_v, Q(x)=C prod_(roots v) f_v,
C positive integer. No bound on number or size of labels or on r; no requirement that G_v be positive away from the actual x. These are inherited exact cut identities when U is the high complement of a downward set in a genuine source forest and cut integer L=P(x). In actual E with beta,gamma=2,5 in either order, C=gcd(P(x),Q(x)), m_v=beta^h_v gamma^w_v A_v, where A_v is product of low ordinary children of v. Ordinary part of C and all A_v are pairwise disjoint squarefree factors, and the ordinary part of P(x) is their product. Here G_v allocation and rational coefficient u_v/v_v may depend on the particular match.

Define
 D=prod_v v_v, M=prod_v max(v_v,u_v ||G_v||_1).
For any vertex subset B, the integer polynomial D prod_(v in B) (u_v/v_v)G_v(z) has l1 norm at most M, and its leading coefficient is strictly positive. D<=M. Norm estimates include the separate summands before combining coincident monomials.

Zero-cluster fact, inherited: a vanishing integer-coefficient power sum at beta with coefficient l1 norm <=N can be sorted by integer exponents and split at adjacent gaps >=J, J=1+ceil(log_beta N). Every resulting cluster vanishes exactly. Indeed the lowest cluster's sum is divisible by beta^(the next cluster's minimum exponent), but its absolute value is <=N beta^(its largest exponent)<that integer; shift all exponents by a common integer if needed; iterate.

## 2. All-length path bound for simultaneous polynomial allocations

**Theorem A.** If U is a single path of arbitrary length r, set
 N=M(2||P||_1+||Q||_1+C(r+1)), J=1+ceil(log_beta N).
Then **g <= (r+1)(J-1)**.                      (A)
No fixed total polynomial degree of the G_v or high-scale assumption needed for this theorem.

Order the path root to leaf 1,...,r. Let H_i=sum_(v<=i)h_v, y_i=beta^H_i, H_0=0,y_0=1; let B_i(z)=D prod_(v<=i)(u_v/v_v)G_v(z), B_0=D. The path recursion telescopes as
 f_1=prod m_v - sum_(i=0)^(r-1) prod_(v<=i)m_v.
Thus two integer power sums vanish:
 D(P(z)-Q(z))-C sum_(i=0)^(r-1) B_i(z)y_i=0,
 DP(z)-CB_r(z)y_r=0
at z=x. Their total coefficient l1 norm <=N. Every nonzero term has exponent k g+H_i at the given point, for one i in {0,...,r}. Split each equation into zero clusters separately. For adjacent terms in a cluster, with indices (k,i),(l,j), record an edge i->j labeled l-k and with actual gap delta in [0,J-1]:
 (l-k)g+H_j-H_i=delta.
This directed multigraph has r+1 vertices, loops/parallel edges permitted.

If all signed label sums on graph cycles were zero, integer potentials s_i with s_0=0 could be chosen such that l-k+s_j-s_i=0 on every edge (choose arbitrary base for each other connected component). Deform z=x t and y_i(t)=beta^H_i t^s_i, t>0. All monomials of each cluster have equal t-power, hence both polynomial identities persist for every t>0. Define
 m_i(t)=(u_i/v_i)G_i(xt)y_i(t)/y_(i-1)(t).
These functions are continuous for t>0 even when G_i has a positive zero. Recursively define f_i(t)=m_i(t) f_(i+1)(t)-1 and f_r(t)=m_r(t)-1. The two equations imply C prod m_i(t)=P(xt), C f_1(t)=Q(xt). Initially all labels positive. Any zero of a nonroot label at t0 in (0,1] forces its parent to be -1 there and positive at1, hence gives a parent zero between t0 and1. Repetition reaches root, contrary to Q(xt)>0. So all labels stay positive on (0,1]. Multiplying row identities yields
 P(xt)/Q(xt)=prod_i(1+1/f_i(t))>1.
But P(0)=0,Q(0)>0, contradiction as t->0. This argument does not divide by any G_i(t) or P(t), and makes no global positivity assumption on them.

Consequently a nonzero signed label sum exists on a fundamental cycle relative to spanning trees of the components. Its length <=r+1. Summing exact edge relations with signs around the cycle gives an integer K!=0 with K g=sum signed delta, so g<=(r+1)(J-1). Compared with previous general simultaneous-allocation determinant bound (r+1)^((r+1)/2) J, the improvement is the linear multiplier. Earlier one-exception-row path bound remains a different special formulation.

## 3. Arbitrary branching at a fixed positive high scale

**Theorem B.** In the setting of Section1, assume fixed t>0 and every f_v+1>=x^t. Let A be number of nonempty antichains of U. Set
 L=max(1,ceil((d+1)/t)), eta=min(t,1)/2,
 h0=ceil(2(d+1)/eta)+1, S=sum_(j=0)^h0 L^j,
 K0=max(1,2/eta,3+4LS), D0=3d+q+4,
 N=M(2||P||_1+||Q||_1+C(A+1)), J=1+ceil(log_beta N).
Then **g<=K0 D0 (r+1)^L J**.                    (B)
No assumption of fixed width/branching/depth; constants depend on fixed degrees and t. No assumption of bounded total G-degree either (large g in the nontrivial proof forces it <=d).

Proof. For each subtree U_v let
 M_v=prod_(w in U_v)m_w, H_v=sum_(w in U_v)h_w, d_v=sum_(w in U_v)deg G_w,
 lambda_v=H_v+d_v g.
Write Htot=sum h_v, dG=sum deg G_v, W=Htot+dG g=sum_(root v)lambda_v. All lambda_v nonnegative and <=W. Recursion shows M_v>=f_v+1, and
 f_v/M_v=prod_(child w)(f_w/M_w)-1/M_v.
Hence the exact forest root-product expansion is
 Q(x)=C sum_(I antichain incl empty) (-1)^|I| prod_(v outside union_(w in I)U_w)m_v.
Subtract empty term using P(x)=C prod m_v. The two cleared equations are
 D(P(x)-Q(x)) + C sum_(I nonempty) (-1)^|I| D prod_(v outside union U_w)m_v=0,
 DP(x)-CD prod_(v in U)m_v=0.
Each has integer coefficients after substituting the G_v polynomials and powers beta^h. Combined coefficient norm <=N. Terms in the first equation from a nonempty antichain have exponent
 W-sum_(v in I)lambda_v-j g, j>=0 integer,
with strictly negative coefficient for each leading singleton term (|I|=1,j=0). Terms from D(P-Q) have exponent k g.

If g<=J then (B) is immediate. Otherwise use the second equation: top exponent dg of DP and W of CD prod m must differ by <J. If the greater of these exceeds the other by >=J, its term is isolated in a highest cluster (same-side consecutive monomial exponents differ by >=g>J), impossible. Thus |W-dg|<J and dG<=d since Htot>=0. Also lambda_v<=W<(d+1)g. The subtree upper bound M_v<=M beta^lambda_v follows from coefficient norm and denominators, hence lambda_v>=tg-log_beta M>=tg-J. Pairwise disjoint antichain subtrees give
 x^(t |I|)<=prod_(v in I) M_v<=P(x)/C<=||P||_1 x^d.
Thus |I|<=L, A+1<=sum_(j<=L)binom(r,j)<=(r+1)^L. In total both equations have at most T=D0(A+1) nonzero monomial occurrences (count repetitions). Each zero cluster has exponent diameter <Delta=TJ.

If Delta>=eta*g/2, conclude g<=2Delta/eta. Otherwise every lambda_v>=eta*g, using J<=Delta and eta<=t/2. Choose for each negative leading singleton term a positive term in its zero cluster. If the partner comes from D(P-Q) at exponent k g, then |lambda_v-(d-k)g|<2Delta. Otherwise it comes from a nonempty antichain I and j>=0 and
 |lambda_v-(sum_(w in I)lambda_w+jg)|<Delta.
It cannot be a leading singleton since those coefficients are negative. Thus |I|>=2 or j>=1. In either case each w in I satisfies lambda_w<lambda_v-eta*g/2, using eta<=1 and Delta<eta*g/2. These dependencies form a decreasing-weight DAG of depth at most h0; fan-in <=L. Induct from vertices of smallest weight to get integers k_v with |lambda_v-k_v g|<=2Delta S: for a D(P-Q) partner use d-k, for the other partner use j+sum k_w. Error recurrence is at most 2Delta+sum child errors, bounded by the geometric sum in S. All k_v integers; they need not be positive.

If g<=(3+4LS)Delta conclude (B). Otherwise the sum over roots obeys |(sum_root k_v-d)g|<=2L Delta S+J<g, so sum_root k_v=d. Give each antichain term slope d-sum_(v in I)k_v-j and each polynomial term its degree k. The error between actual exponent and slope*g is at most J+2L Delta S. The second equation's terms have slopes equal to their polynomial degree on DP, and d-j on the product side (j degree loss from its leading monomial), with error at most J. For any two terms in a common cluster, their integer slope difference times g has absolute value <(3+4LS)Delta<g. Hence slopes equal within each cluster of both equations.

For u>0 let z=xu and define Y_v(u)=beta^H_v u^(k_v-d_v). Deform multipliers by
 m_v(u)=(u_v/v_v)G_v(xu)Y_v(u)/prod_(child w)Y_w(u).
(The symbol u>0 is the deformation parameter, u_v fixed integer numerator.) All functions continuous on positive u; subtree product equals (prod_(w in U_v)(u_w/v_w)G_w(xu))Y_v(u) identically, without division by G polynomials. Both cleared equations persist: each monomial's u-power equals the assigned slope, since sum_root k_v=d and sum_root d_v=dG. Reconstruct labels by recursion. The forest root-product antichain expansion is a polynomial identity in multipliers and holds even at zeros (can prove by direct induction, or first away from zeros and then continuity). Thus P(xu)=C prod m_v(u), Q(xu)=C prod_root f_v(u). Any label zero on (0,1] propagates to a root zero by continuity as in Theorem A, contradiction. Positive labels then imply P(xu)/Q(xu)>1, inconsistent with limit0. Therefore g<=K0 Delta, proving (B).

## 4. Quantitative splitting of an individual irreducible value

Now beta=5,gamma=2, fixed coprime monic P,Q as above, genuine exact source cut, so C=gcd(P(x),Q(x))<=fixed positive Bezout integer C*. Factor
 P(X)=X^j prod_(l=1)^s F_l(X)^(e_l),
j>=1, monic distinct nonmonomial irreducible F_l in Z[X]. For large g all F_l(x)>0. Classical p-adic logarithm consequence of Kunrui Yu1999 (previous primary audit and linear-path-cycle proof Section3): v2(F_l(5^g))=O(log(2+g)), v5(F_l(5^g))=O(1) from F_l(0)!=0. The ordinary part O(F_l(x)) is thus exp(Theta(g)). If any e_l>=2, ordinary squarefreeness of P(x) fails eventually; discard such P entirely. If s=0 then P(5^g) is odd while U nonempty supplies at least one2, impossible. Assume s>=1,e_l=1. Ordinary parts of all F_l evaluations are pairwise coprime and squarefree for actual matches. Sum row cross exponents <=v2(P(5^g))=O(log(2+g)); in particular r=O(log(2+g)).

For each l and each high row v let A_(v,l)=gcd(A_v,F_l(x)), so A_v=prod_l A_(v,l). Choose s(l) to maximize A_(v,l) over high rows. Put
 E_l=log_5[O(F_l(x))/A_(s(l),l)]>=0,
 G_v(X)=prod_(l:s(l)=v) F_l(X).
This deliberately allocates different irreducible factors to different rows, and permits many unassigned rows. The exact multipliers admit the representation
 m_v=beta^h_v b_v G_v(x), b_v=2^w_v A_v/G_v(x),
with positive rational b_v=u_v/v_v in lowest terms.
For a fixed l, the unassigned ordinary factors in all other rows have product <=O(F_l(x))/A_(s(l),l). The ratio in the assigned row after cancellation has denominator F_l(x)/A_(s(l),l). Therefore multiplying rational numerator/denominator heights gives
 prod_v max(u_v,v_v)
 <= 2^(sum w_v) prod_l [ (F_l(x)/O(F_l(x))) * (O(F_l(x))/A_(s(l),l))^2 ].
Indeed write each b_v as smooth2 power times unassigned ordinary factors times inverse of the product of the assigned ratios F_l(x)/A_(v,l); reducing a fraction can only lower both numerator and denominator. Also prod_v ||G_v||_1 <=prod_l ||F_l||_1 fixed. It follows
 log_5 M <=2 sum_l E_l + O(log(2+g)).
This is a bound on the product of heights, not a maximum times r, and requires no uniform ordinary-prime-size bound. Part of F_l's ordinary value may lie in C, but that part <=C*.

For high path apply Theorem A:
 g <=(r+1)(2 sum_l E_l + O(log(2+g))).
So for all sufficiently large actual matches some l satisfies
 **E_l>=c g/log(2+g)**,
and the product of the ordinary factors of F_l(x) in high rows OTHER than s(l) is >=5^(c1 g/log(2+g)) after decreasing c1 to absorb bounded C*. Necessarily r>=2. Since r=O(log g), the second-largest A_(v,l) for that SAME factor satisfies
 **A_(2,l)>=5^(c2 g/log^2(2+g))**.
In a general high forest with f_v+1>=x^t fixed t>0, apply Theorem B. For sufficiently large g the antichain count A+1<=(r+1)^L follows directly from the disjoint subtree mass bound (regardless of J), so J<=log_5 M+O(log(r+1)+1). Consequently for some l the mass in rows OTHER than its largest is
 **>=5^(c3 g/(log(2+g))^L)**,
and its second-largest row product >=5^(c4 g/(log(2+g))^(L+1)). Constants depend only on fixed P,Q (and t in general forest); effective given explicit Yu constants and rational positive t or rational lower bound. This generalizes the previous simultaneous allocation conclusion which required bounded r, and the single-star large-cofactor result which only forced dispersion of the WHOLE frontier. Here one individual polynomial VALUE must itself be split with large mass into different high rows even when high size grows.

Concrete finite-condition corollary: if for each l the ordinary part O(F_l(5^g)) is a prime times a cofactor <=g^D for fixed D (or more generally log cofactor=o(g/log^L g)), then no divergent matches in this scope. In fact E_l<=log_5(cofactor)+log_5 C*, since if the prime lies in C it is bounded, otherwise the maximizing row contains at least that prime. This applies with arbitrary distribution of the different large primes among different rows. Similarly, a fixed finite number of bounded-cofactor prime factors distributed one per distinct polynomial value cannot evade the theorem. It is NOT proved that every fixed polynomial value has this concentration property. General splitting can occur in integer evaluations of irreducible polynomials, and no impossibility of that is inferred. For beta=2 the algebraic bounds A,B and product-height argument remain valid, but v5(P(2^g)) does not bound r, since a row can have w_v=0; no unconditional log-size conclusion for the binary high forest.

## 5. Source and scope

Fresh public status checks: https://lefttosolve.com/p/Erdos1052.erdos_1052 and https://www.erdosproblems.com/1052 and https://openproofnetwork.org/problems/erdos-1052/ all open. Prior detailed upstream PR/source audit retained; no new upstream GitHub requests due to prior429. Yu1999 bibliographic metadata checked https://researchportal.hkust.edu.hk/en/publications/p-adic-logarithmic-forms-and-group-varieties-ii/ ; direct PDF https://bibliotekanauki.pl/articles/1390501.pdf not accessible this turn. Use previously audited theorem, not claim of a fresh primary PDF read. Theorems A,B are elementary; Yu used only for the specialization to genuine five-source matches and effective logarithmic valuation estimates. Inherited fixed-polynomial deficient-cut reduction requires fixed polynomial and fixed scales, and its threshold is ineffective. No forced deficient cut, no moving-degree uniformity, no unrestricted splitting exclusion, no absolute a/e/X/vertex cap, no fixed-e binary escape solution. Original H2 open.

## 6. Verification

audit.mjs commit 7d79dc2d90f1704fa3e52292eb2c359ea69ace1b blob ae1945cb89380fdbc94b4c907185a98b59d53fa5 exact readback. Two deterministic exact BigInt runs of same implementation, identical:78 artificial paths,157 artificial general forests,38 genuine nonempty-cut controls from three known E outside H2 (artificial monic P,Q representations at x=beta),377 nonconstant monic allocations (counted with occurrences),790 zero clusters,14959 term checks,122 fundamental cycle witnesses,5511 antichains,1358 subtree weight checks,273 root weight sum checks,300 arbitrary ordinary-factor allocation matrices testing rational height product,3600 abstract decreasing-weight recursion steps. Artificial polynomials are not actual leading truncations; synthetic labels need not be prime; abstract recurrence controls not actual solutions. Counts overlap. Tests do not establish analytic estimates or global finiteness. No new Lean/kernel/axiom or official checker, official submission, old repo writes, assignment/lease/automation changes. No justified completion percentage increment.
