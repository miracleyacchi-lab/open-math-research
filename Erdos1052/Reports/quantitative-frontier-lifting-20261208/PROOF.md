# Quantitative polynomial gcd lifting, branching-split dichotomy, and power-saving exponent count (2026-12-08 JST)

Status M/C/O. Exact assigned H2 remains Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, literal source b9ea54b770ec502f2dc5884bfa3e4178546b9985 reread; both e parities and every original hypothesis retained. Start ledger bb41e8fcbdac0fbfd0e69141a8e9afbbfaeae688 (1,496,622 characters) retrieved, targeted overlap reviewed; previous gcd-lifting proof bcb8b60e18d8e3bbd3b186cbd1e9fb98d0940725 and frontier-factor-arrival proof 874f17bacd6f8c4e888c165ada5e57cb0c213b1f read/compared. Concurrent monic-boundary-charge research retained. Workflow/source/verification read. Earlier qualitative bounded-path lifting is inherited; the new result is an effective quantitative bound WITHOUT bounded path length, the split-or-depth dichotomy, and an elementary power-saving count of possible base exponents. Not an archive-wide independent reproof or a world-priority claim.

## 1. Exact cut setting and hypotheses

Let beta=2 or 5 and x=beta^g, integer g>=1. Let P,Q be FIXED monic polynomials in Z[X], coprime over Q[X], with P(0)=0, Q(0)>0, Q(z)>0 for real z>0. Write d=max(deg P,deg Q)>=1. An actual complete selected ordinary-prime source forest is cut into a downward low set A and its nonempty high complement U. For v in U, write p_v for its prime label and m_v=(p_v+1)/prod_(high children w)p_w. Ordinary supply uniqueness and telescoping give the inherited exact identities
 Q(x)=C prod_(high roots v)p_v,
 P(x)=C prod_(v in U)m_v,
 C=gcd(P(x),Q(x)),
 m_v=gcd(P(x),p_v+1).
These identities apply when the exact cut integer L=Q(x)F(U) equals P(x); F(U)=prod_(p in U)(1+1/p). They do NOT assert an arbitrary cut is a polynomial match. For a primitive cyclotomic Q and distinct monic leading truncation P of the same degree, polynomial coprimality and the Q positivity hypotheses are automatic. We do not assume the existence of a uniform bound on ordinary primes, depth, cross-charge or boundary mass.

The path theorem below is purely algebraic and even applies to positive integer labels p_v>=3 satisfying these identities, not necessarily prime, when U is a path. The branching theorem uses distinct prime labels for assignment of polynomial factors.

## 2. Uniform monic-integer polynomial lifting and explicit heights

Use coefficient l1 norm. Set
 K=(2+||P||_1)^d,
 K1=(d+1)(K+1)^(d+1),
 A0=max(2,4^d,(2 K1 K)^d),
 B=d+1,
 M0=max(2,||Q||_1,(2+||Q||_1)^d,|Res(P,Q)|),
 L0=ceil(log_beta M0), L1=ceil(log_beta A0), V=ceil(log_beta K),
 C0=L0+L1+d V+1.
All are effective constants determined solely by fixed P,Q,beta. The elementary Cauchy root bound gives norm<=K for every monic divisor of P, since the roots have absolute value <=1+||P||_1 and a degree<=d monic factor has norm at most the product of 1+absolute root values.

Suppose p_v=F(x)/D with F monic integral, F(z)>0 on [0,infty), D a positive integer. Since p_v>=3, F is nonconstant. Define monic integer polynomials
 H=gcd_Q[X](P,F+D), R=P/H, G=(F+D)/H,
 and the positive integer D'=gcd(D R(x),G(x)).
As F+D is monic positive on [0,infty), H,G are positive there (no roots on that interval, monic). In particular H(0)>0,G(0)>0. R,G coprime. At the actual point,
 D m_v=gcd(D P(x),F(x)+D)=H(x)D',
 prod_(high children w)p_w=G(x)/D'.                         (1)
This is exact without asymptotic limits or any assumption of bounded coefficients.

Put M=max(2,||F||_1,D). Monic long division by H gives ||G||_1<=K1||F+D||_1<=2K1 M: there are at most d+1 quotient coefficients, and each subtraction increases the residual norm by at most 1+||H||_1. Bezout's resultant identity supplies integral polynomials A,B with AR+BG=Res(R,G); hence D' divides D Res(R,G). The Sylvester determinant and Hadamard give
 |Res(R,G)|<=||R||_1^(deg G) ||G||_1^(deg R)<=K^d(2K1 M)^d.
This includes constant monic factors (resultant1). Consequently
 max(2,||G||_1,D')<=A0 M^B.                                (2)
Every monic factor J of G also satisfies ||J||_1<=(4M)^d, by Cauchy's bound on roots of F+D; hence if a child is represented by J(x)/D_w with D_w<=D', its new height has the SAME upper bound A0 M^B. No factor norms from variable degrees beyond d are used.

## 3. Effective path-length theorem (all r)

Assume U is a single nonempty path, r vertices. Start F_1=Q,D_1=C. Since polynomial P,Q coprime, C divides |Res(P,Q)|, hence height<=M0. Apply (1) along the path: for each i<r the unique child is p_(i+1)=G_i(x)/D'_i. Set F_(i+1)=G_i,D_(i+1)=D'_i; at the last row put F_(r+1)=G_r,D_(r+1)=D'_r (child product=1), with no requirement that final F is constant. The construction is valid for EVERY r, at the same actual x, and all intermediate F positive at zero. Degrees satisfy sum_i deg H_i=deg Q-deg F_(r+1)<=d. From (2), writing M_i=max(2,||F_i||_1,D_i), the exact ceiling logarithms obey
 ceil(log_beta M_(i+1))<=B ceil(log_beta M_i)+L1,
 so ceil(log_beta M_(r+1))<=(L0+L1)B^r.
The ratios in (1) telescope exactly:
 P(x)=D_(r+1) prod_i H_i(x).                              (3)
When g>V, H_i(x) differs from the positive integer H_i(0) by a multiple of beta^g; v_beta(H_i(x))=v_beta(H_i(0))<=V. At most d of H_i are nonconstant, since each such factor uses >=1 degree and constant monic factor=1. Since P(0)=0, v_beta(P(x))>=g. Thus
 g<=log_beta D_(r+1)+d V<=C0 B^r.
For g<=V the same bound is immediate. We have proved the EFFECTIVE all-length estimate
 **g<=C0 (d+1)^r.**                                      (4)
No lower bound on size of each high label, concentration of boundary primes, bounded total cross-charge, or p-adic logarithm theorem was needed for (4). This improves the previous qualitative exclusion of bounded-length paths, not the earlier conditional linear-cycle bound in its separate coefficient parameter J. In particular a fixed upper bound M on v2(P(5^g)) yields explicit g<=C0 B^M for five-source paths with exact matches, regardless of the arithmetic boundary allocation.

## 4. General branching: effective no-split bound and a dichotomy

Now let U be an arbitrary high forest of distinct ordinary primes. Start from Q(x)=C prod_roots p_v. Factor Q into monic irreducible integral factors, with occurrences counted. If a factor contains two distinct high root primes in its numerical evaluation, record an arithmetic split and stop this lifting process. Otherwise assign to each high root one factor J containing it. Distinct root primes then have distinct assigned factor occurrences; J(x)/p_v is a positive integer D_v, and the product of all assigned denominators times all unused factor evaluations equals C, so D_v<=C. Each root's F_v=J has degree>=1 and initial height<=M0. All these factors are positive on [0,infty).

At an already lifted vertex apply (1). Factor G. If any irreducible factor J(x) contains two distinct high child primes, record an arithmetic split. Otherwise assign factors to the children by exactly the same rule, obtaining p_w=F_w(x)/D_w with D_w<=D'. The bound (2) propagates to each child. This procedure may STOP on a split even when other assignments might exist; it is a sufficient constructive lifting alternative, not an equivalence with every possible algebraic representation. It is never claimed that an irreducible polynomial evaluates to a prime.

If the whole forest is lifted, for every row
 sum_children deg F_w +deg H_v<=deg F_v.
The sum of root degrees <=d, so sum_v deg H_v<=d and at every depth the sum of degrees is <=d. As each vertex has positive degree, the number r of high vertices is <=d h, where h is the maximum number of vertices on a root-to-leaf path. At depth j (root depth0) ceiling log height <=(L0+L1)B^j; log_beta D'_v<=(L0+L1)B^h. Multiplying row identities in (1),
 P(x)=C prod_v H_v(x) D'_v/D_v.
When g>V take beta valuations, discard the nonpositive denominator contributions, and use sum deg H<=d:
 g<=L0+d V+r(L0+L1)B^h.
Including g<=V gives the explicit all-branching no-split bound
 **g<=C0(1+d h)B^h.**                                    (5)
In particular along any divergent sequence of exact matches, successful lifting throughout forces h>=c log g for all sufficiently large g (for example h>log_B(g)/2 eventually).

For exact proper leading truncation P of degree-d monic Q, let k=d-i_* where i_* is the largest omitted nonzero coefficient index, which is negative in an actual positive-error match. Thus k>=1 integer. Inherited exact minimum-high argument, rederived here: F(U)-1=(P(x)-Q(x))/Q(x)<=K2 x^(-k) for all large x, so for every p_v in U, 1/p_v<=F(U)-1 implies p_v>=c2 x^k with c2>0 fixed. No particular threshold t is required for this lower bound.

If h<=log_B(g)/2, then all lifted polynomial heights before a recorded split are at most exp(O(sqrt(g))), by (2) and the factor norm bound. A split factor J is monic irreducible of degree m<=d. Since its evaluation contains two DISTINCT high primes, J(x)>=c2^2 x^(2k). But J(x)<=||J||_1 x^m, with log_beta||J||_1=O(sqrt(g)) uniformly over such short lifts. Hence m>=2k for all sufficiently large g (integer k,m). Together with (5), this gives the dichotomy for arbitrary actual fixed-polynomial exact truncation cuts:
 **either h>log_B(g)/2, or the described lifting encounters an irreducible factor of degree at least 2k whose value contains two distinct high primes.**
No assumption of fixed width, depth, topology, or diffuse/concentrated boundary factors. Applies in both orientations. If k>d/2 the split alternative is impossible, and independently an antichain cannot contain two high vertices: their subtree multiplier product is >=(p+1)(q+1)>=c2^2 x^(2k)>P(x)/C. Thus a single path is forced for all sufficiently large g, even if the original cutoff scale t was <=d/2. For k<=d/2, arithmetic splits remain unresolved; no claim of lifting every forest.

## 5. Five-source logarithmic length and an elementary power-saving count

For beta=5 and exact high path matches, each ordinary row has m_v even (high children are odd), so r<=sum v2(m_v)<=v2(P(5^g)). Prior classical Kunrui Yu p-adic logarithm consequence gives v2(P(5^g))=O(log(2+g)) for fixed nonzero polynomial P and nonzero evaluations. This is inherited, not a new effective log constant derived here. With (4), r=Theta(log g) along any divergent exact single-path match sequence. This does not itself contradict arbitrarily growing g.

NEW count does NOT require Yu. Factor P=X^j R0 with j>=1 and R0(0)!=0, b=deg R0. Since 5^g odd, v2(P(5^g))=v2(R0(5^g)). If b=0 then R0=1 and no nonempty high path match. Otherwise 1<=b<=d-1.

Elementary residue lemma: for any monic integer polynomial f of degree b>=1 and m>=1, its integer evaluations divisible by 2^m occupy at most b residue classes modulo 2^s, s=ceil(m/b). Otherwise choose b+1 integers x_i from distinct such classes. Lagrange interpolation of the leading coefficient gives
 1=sum_(i=0)^b f(x_i)/prod_(j!=i)(x_i-x_j).
Each summand has v2>=m-b(s-1)>=1, contradiction. This uses only integer/rational valuations and works for repeated roots, without assuming nonsingular Hensel lifts. By LTE, v2(5^u-5^v)=2+v2(u-v) for distinct nonnegative u,v. Thus exponents g with 2^m|f(5^g) lie in at most b residue classes modulo 2^max(0,s-2).

Let N<=g<2N and suppose some actual solution (not necessarily same solution for distinct g) yields the fixed P,Q exact high-path match. By (4),
 v2(R0(5^g))>=r>=m_N=max(0,ceil(log_B(N/C0))).
For sufficiently large N use the residue lemma with m_N>=1. The modulus is >=constant*N^delta, delta=log 2/(b log(d+1))>0, and delta<1 since d>=2,b>=1. Therefore at most O_(P,Q)(N^(1-delta)) such g lie in [N,2N). Sum dyadic ranges:
 **#{1<=g<=T : some actual exact high-path match for fixed P,Q,beta=5} = O_(P,Q)(T^(1-delta)).**  (6)
This counts BASE EXPONENTS g, not unitary perfect numbers, not all possible exponents e, and not all actual H2 candidates. The constants in this count are effective for exact matches. In particular for fixed primitive Q, every proper leading truncation with k>d/2 is covered eventually (there are finitely many P, take the smallest positive delta over nonmonomial candidates); for any fixed cutoff t>d/2 and epsilon>0, the inherited p-adic Subspace Theorem deficient-cut result reduces such cuts to these finitely many exact matches. The latter reduction has its original ineffective threshold. No moving-degree uniformity or forced occurrence of high-scale deficient cuts. Density zero or a power-saving count does NOT imply finiteness.

## 6. Verification, source audit, remaining gap

Local Python/SymPy1.14.0 exact audit.py run twice with byte-identical outputs. Local source Git blob ea48fe882ae267333ee395581107ef027f715ba3, SHA256 5430c76cd765b7e0e497de29633597865c76f9d3dc849359f10ed040d360b2c3; published commit 9e9c4806e16785b60565657e07ae48230501352c, exact readback and local blob match. Result SHA256 01eff6a8fd8b230507668f7237b29d1b0be5762395996c063d24a40674d9cee7. Counts:3 known exact E outside H2,42 genuine nonempty cuts (38 with artificial monic polynomial representation used in branching audit),227 path controls,1732 path height recurrences,1934 row gcd/resultant bounds,46 synthetic prime-fork and46 synthetic generic polynomial forest controls,74 verified split witnesses,156 successful child allocations,56 fully lifted forests including46 branching forests,108 residue packing controls (92 nonempty integer classes,77 nonempty exponent classes). Counts overlap. Synthetic integer paths may have composite labels; all polynomial controls artificially represent a single numerical identity, not actual leading truncations. Two repeated executions of the same implementation are not independent proofs; finite tests do not establish asymptotic results. Local lean/lake absent; no new Lean/kernel/axiom or official checker run.

Public Left to Solve https://lefttosolve.com/p/Erdos1052.erdos_1052 and Open Proof Network https://openproofnetwork.org/problems/erdos-1052/ current retrieved pages remain OPEN; Erdős Problems https://www.erdosproblems.com/1052 lists OPEN; GCL and Erdős Problem a Day report fixed-component finiteness, not uniform bound. Prior detailed upstream PR review retained, no new upstream requests after earlier rate limiting. Yu1999 publisher metadata freshly retrieved https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/89/4/110761/p-adic-logarithmic-forms-and-group-varieties-ii DOI 10.4064/aa-89-4-337-378. Two direct PDF URLs not accessible this turn; previous primary theorem verification retained, not claimed freshly reread. Prior Evertse p-adic Subspace Theorem reduction used only in last conditional corollary. New bounds (4),(5),(6) elementary. No old repo, role/lease, automation or official submission changes. H2 remains OPEN: arbitrary low-scale arithmetic splitting, moving exponent patterns, fixed-e binary escape, unbounded X and absence of forced deficient cuts are not excluded. No absolute a cap or justified completion-percentage increase.
