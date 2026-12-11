# Moving-coefficient aggregate theorem and compressed transverse residual escape

2026-12-11 JST. Status M/C/O: mathematical proof with cited unconditional gcd input and explicit prior paper-level dependencies; exact finite arithmetic replays; no Lean/kernel/official checker or node closure. Initial shared ledger 2a4c20fc12631fafa5ed761ea31402b9a627b0b9 includes concurrent polynomial-forest-barrier. Relevant previous aggregate, residual, source-character and compressed-root reports compared; official parent/R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 / f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread unchanged. Public #1052 and Left to Solve root explicitly open; individual R2.H1 and R2.H2 pages inaccessible in web tool. Targeted comparison, not full archive reproof, worldwide priority or complete official reduction/lease audit.

Credit ../aggregate-template-residual-20261209/PROOF.md (e7ffe7a017f7063a51176cc881ec53bb00cb8e20) for the short-relation resultant and low/high-cost combination in uncompressed positive-real-root templates, ../growing-template-cofactor-20261205/PROOF.md (4c6463a0be1d05bf0e4a86b0910c8af699b5125b) for earlier effective template estimates, ../smooth-cofactor-prime-power-aggregate-20261211/PROOF.md (3bd45431f8750847c6e7e31d22d48d3706ce76fe) for the fixed-family prime-power small-mass theorem and all-dyadic binary mass gap, ../compressed-binomial-factor-rigidity-20261211/PROOF.md for macroscopic root classification, and ../valuation-coset-compressed-forest-20261211/PROOF.md for odd-source pointwise obstruction. New: bounded-degree normalization of ALL multiplicatively dependent irreducible factors independent of coefficient heights, moving-coefficient aggregate for prime powers and unbounded smooth cofactors even without positive real root, an excess-cost budget allowing arbitrarily many low-cost roots, and application to denominator-free compressed trees with unbounded unit runs. The short-relation method itself is inherited; its new application is not credited as a new external theorem.

## 1. Aggregate theorem, with varying coefficients

Fix rational prime beta, a finite rational-prime alphabet S containing beta, D>=1, fixed B0>=0 and C0>0. For each positive N let q_i=p_i^f_i, distinct bases p_i, be any collection satisfying q_i|beta^N+1. Choose
  c_i q_i = F_i(beta^n_i), n_i>=0 integer,
where c_i positive integral S-smooth, F_i=A_i(X)/d_i nonzero, A_i integral polynomial of degree <=D, d_i positive S-smooth integer. The representations may vary with i and N. Set H_i=max(2, d_i, ||A_i||_1), B_i=1+ceil(log_beta H_i), where the polynomial norm is the sum of absolute coefficients. Assume only
  sum_i (B_i-B0)_+ <= C0 sqrt(N).                         (1)
Here t_+=max(0,t). Arbitrarily many roots with B_i<=B0 cost nothing; no bound on the size of any cofactor, exponent f_i, or evaluation exponent n_i.

Then for any 0<eps<=1 there are fixed constants C,r (r nonnegative integer) depending on beta,S,D such that
  limsup_(N->infty) (1/N) sum_(log_beta q_i<=eps*N) log_beta q_i
     <= C eps (1+ln(1/eps))^r.                          (2)
In particular max_i log_beta(q_i)/N ->0 implies sum_i log_beta(q_i)=o(N). The independent-factor part in fact has mass o(N) WITHOUT the small-root assumption. Both assertions hold for any subsets (budget decreases). The inequality (2) depends on (1) for independent parts but its limiting right side can be taken independent of B0,C0. Convergence rates need not be effective.

Discard fixed bases p in S, whose total log prime-power mass O(log(N+1)) follows from LTE at fixed primes dividing beta^N+1. Factor
  A_i=c'_i prod_j P_ij
with primitive positive-leading irreducible integer nonconstant P_ij, listed with multiplicity, and nonzero integer content c'_i (sign allowed). Since d_i,c_i S-smooth and p outside S,
  f_i=v_p(c'_i)+sum_j v_p(P_ij(beta^n_i)).
Each P_ij evaluated nonzero and has all prime factors in S union {p}; degree and number of factors <=D. Write q'_ij=p^v_p(P_ij(beta^n_i)), retaining only positive exponents. Each divides q_i and the source, even if several factors share p. Do NOT assume distinct factors of the moving polynomials are coprime in value. Group by factor index j=1..D when applying estimates requiring distinct bases.

Content mass: for B_i<=T fixed there are finitely many possible contents, so distinct bases contribute O_T(1), including repetitions of content values. For B_i>T>2B0, sum B_i<=2C0 sqrt(N); high-content log mass <=that sum. Hence content mass o(N). Monomial factor X has no p outside S. This leaves nonzero-constant irreducible factors.

## 2. Independent factors: effective individual estimate plus low/high aggregation

Call irreducible P independent if its roots are multiplicatively independent of beta (either all or none by conjugacy). Let d=deg P<=D, L=max(1,ceil(log_beta||P||_1)). For any Q=p^f dividing both P(beta^n) and beta^N+1, choose integer K>=1. Pigeonhole on K+1 residues j n mod N in [0,N) gives integers 1<=k<=K,u,r with kn=uN+r, |r|<=ceil(N/K). Consequently Q divides G(beta^n), where
 G(X)=X^k-(-1)^u beta^r if r>=0,
 G(X)=beta^(-r) X^k-(-1)^u if r<0.
Every root of G is multiplicatively dependent on beta; thus Res(P,G) is a NONZERO integer. Integral resultant Bezout identity gives Q|Res(P,G), including full prime-power multiplicity. Hadamard on Sylvester matrix gives
 log_beta Q <= k L+d(|r|+1) <= K L+D(N/K+2).
Choose K=ceil(sqrt(DN/L)); obtain
 log_beta Q <= 2 sqrt(DNL)+L+2D.                        (3)
This part needs NO smoothness or prime-value hypothesis.

For a primitive irreducible factor P of A_i, |LC(P)|<=H_i (leading coefficient divisibility) and every root of A_i has modulus <=1+H_i (Cauchy bound). Expanding the root product gives ||P||_1<=H_i(2+H_i)^D<=H_i^(2D+1), so L=O_D(B_i). For B_i>T>2B0, summing (3) over at most D factors with multiplicity gives
 sum_high log_beta Q <= C_D sum_high(B_i+sqrt(N B_i))
   <= 2 C_D C0 sqrt(N)+2 C_D C0 N/sqrt(T).
Hence its limsup normalized by N is O_D(C0/sqrt(T)).

For B_i<=T, there are finitely many independent P. At fixed good rational primes outside leading coefficient/discriminant/ramification primes, for every place over p one root alpha of P has beta^n-alpha divisible to valuation f in the local ring, because all other linear factors reduce to units. Both alpha^(2N)-1 and beta^(2N)-1 therefore have at least valuation f. The sum of local minima over all roots and places, with absolute local-degree normalization, dominates f log p. Distinct bases and grouping by at most D factor slots permit bounding all low independent mass by a constant times the sum over finitely many alpha of lgcd(alpha^(2N)-1,beta^(2N)-1), plus O_T(log N) for the fixed bad bases (LTE). Corvaja-Zannier, 2005 Corollary1, DOI 10.1007/s00605-004-0273-0, in Bartolome-Bilu-Luca, Acta Arith.159 (2013), Theorem2.2 p103, yields o(N) for each independent pair. PDF page image and theorem read this turn: https://www.impan.pl/shop/en/publication/transaction/download/product/82332 . Finite palette is applied only at fixed T; no uniform CZ estimate for moving polynomials asserted. Taking T->infinity after the limsup proves independent-factor mass o(N). This strengthens the old positive-root/prime-only residual argument to full prime-power valuations of arbitrary independent irreducible factors.

## 3. Dependent factors: finite normalized family despite arbitrary heights

Let P primitive irreducible degree d<=D, nonzero constant, with a dependent root
 alpha=zeta beta^(r/s), s>=1, r integer, gcd(r,s)=1 (take s=1 if r=0), zeta root of unity.
Every conjugate has absolute value beta^(r/s) since each satisfies a fixed binomial power relation. The rational nonzero constant/leading coefficient ratio of P has absolute value beta^(rd/s). Its rationality forces s|d, hence s<=D. Moreover zeta belongs to Q(alpha,beta^(1/s)), of degree <=ds<=D^2, so if m is its order then phi(m)<=D^2. The elementary inequality phi(m)^2>=m/2 (prime-power factors are >=1 except the factor 1/2 at 2 to exponent1) gives m<=2D^4. Write r=s k+r0, 0<=r0<s. Then alpha=beta^k alpha0, with alpha0 among the FIXED FINITE set zeta beta^(r0/s), independent of coefficient height, k unrestricted in Z.

Let G be the primitive integral minimal polynomial of alpha0 with positive leading coefficient. Since rescaling the argument by beta^-k changes coefficients only by beta powers, primitive normalization gives
 P(X)=beta^j G(beta^-k X)
for an integer j (uniqueness of primitive integral polynomial, or content in Z[1/beta]). Away from beta the evaluated valuations agree. For n-k>=0 use G(beta^(n-k)); for n-k<0 use the reciprocal G*(X)=X^deg(G) G(1/X) at beta^(k-n). The latter differs from G(beta^(n-k)) only by a power of beta. Thus the non-S part of |P(beta^n)| equals that of one of these fixed-family integral evaluations. Since its only possible prime outside S is p, Q=p^v_p(P(beta^n)) with Q|beta^N+1 can be written as
   c0 Q=|G0(beta^h)|, h>=0,
with c0 integral S-smooth, G0 in a fixed finite family depending ONLY on beta,D (include both signs, all reciprocals). The variable polynomial P may have arbitrarily large coefficients; no cost on it is needed for this step.

Apply the fixed-family prime-power aggregate theorem of ../smooth-cofactor-prime-power-aggregate-20261211/PROOF.md sections1--3, with S as above. For each factor slot j<=D, the bases p remain distinct and log_beta Q<=log_beta q_i<=eps*N. Therefore total dependent mass satisfies limsup/N <=C eps(1+ln(1/eps))^r with fixed constants. This uses the predecessor proof's norm decomposition and reciprocal smooth-divisor tail, not an unproved new gcd theorem; its proof was reread. Summing with independent/content parts proves (2), hence the uniform sublinear-to-total result. In particular any sequence of collections with all log q_i=o(N) uniformly and sum log q_i>=delta N must have sum(B_i-B0)_+/sqrt(N)->infinity for EVERY fixed B0,D (for the chosen admissible representations). Can further charge only the p-bearing independent factor heights and the actual p-part of the content, rather than all coefficients, with identical proof, provided the number of factors per root is <=D.

## 4. Actual compressed forests: transverse residual may grow

Single-five E:
(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p,
a,e>0, P distinct ordinary primes outside {2,5}. Each ordinary prime has unique supplier and tree labels decrease. Let L_T count leaves and K_T internal smooth multiplier !=2 rows (literal official convention; multiplier-2 branch itself not an exception). Fix LOCAL bounds L_T<=L0,K_T<=K0 for the trees to which the theorem is applied. Mark leaves, branches and other exceptional rows; at most m0=2L0+K0 marks per tree. Compress each maximal unary multiplier-2 run above a mark of length t_i>=0:
 P_i=1+2^t_i(2^h_i 5^w_i prod_child P_j-2).
The marked row has h_i>=1,w_i>=0. True root evaluates this recursion, no length bound.

Fix D>=1. For each tree separately choose a scale n>=1, nonnegative integer slopes j_i,k_i, signed offsets d_i,e_i, with
 h_i=j_i n+d_i, t_i=k_i n+e_i, sum_i(j_i+k_i)<=D.
Define its residual R_D(T) as the minimum of sum_i(|d_i|+|e_i|+w_i) over these choices. A minimum exists among nonnegative integer costs (take zero slopes); NOT assumed uniformly bounded. All local h,t,w and scale choices may vary. This allows multiple independent scales as coefficients, unlike a fixed polynomial library. Example h_i=A_i n+B_i m+d_i with fixed bounded A_i,B_i and variable m, whose contribution to R_D is O(m+sum|d_i|+other residuals); different trees may have different n,m. No unrestricted multi-scale claim.

At a minimizing representation the root polynomial is
 Q_i(Z)=1+2^e_i Z^k_i(2^d_i 5^w_i Z^j_i prod_child Q_j(Z)-2).
It evaluates at Z=2^n to p, and has degree <=D. All denominators powers of 2. The denominator exponent needed is at most B=R_D(T): at each recursion add max(0,-d_i)+max(0,-e_i) to the sum of child denominator exponents. The rational coefficient norm is <=2^(3B+2m) by induction: each row contributes at most 4*2^(3(|d_i|+|e_i|+w_i)) times the product of max(1,child norms). Consequently clearing denominators gives H<=2^(4B+2m) (also safe 5B+4m). Thus with fixed B0=1+4m0,
  (B_i-B0)_+ <=5 R_D(T_i).
If total residual over the selected root trees is <=C sqrt(N), (1) holds. Unlike the 2026-12-09 uncompressed result, long unit runs are allowed with only their compressed exponent slope/offset charged. The compressed polynomial need not have a positive real zero (a critical distinction from the older method). Both parities and sibling 8|e are included.

## 5. Consequences for actual single-five forests and odd hubs

A. For any a-divergent exact E sequence, take a collection of binary true roots with bounded local L,K and moving polynomial degree<=D, denominators and cofactors supported in fixed S, and excess budget (1) with N=a. Then there exists delta>0 (depending only on the fixed parameters) such that the total covered log_2 mass <=(1-delta)*a for sufficiently large a. This extends the previous fixed-library coverage gap to the stated varying coefficient budget. It is a PAPER-LEVEL COROLLARY of the earlier macroscopic classification and packet selection, not a new independent proof of those prior theorems.

Justification: the proof in ../fixed-polynomial-aggregate-mass-gap-20261211/PROOF.md section2 and ../smooth-cofactor-prime-power-aggregate-20261211/PROOF.md section5 uses the library ONLY to turn uniformly small covered roots into total o(a), or to bound the limsup small-root mass by a modulus tending to0. The pointwise macroscopic classification depends on local L,K and threshold eta, not library. Replacing the old modulus by (2), and retaining their exact four cases (odd a, diverging largest odd exponent prime, bounded odd support with a divisible by4, signed a=2 mod4), produces the same contradiction to coverage tending to1. More explicitly, odd a gives no macroscopic covered roots; diverging largest odd prime gives at most half the asymptotic mass in macro roots by the prior unit-value norm classification, rest controlled by (2) as eta->0; bounded odd support with a divisible by4 selects a packet with log mass>=c a and no macro covered roots (9-free or shifted mandatory composite Mersenne exponent; fixed b=4 treated by the auxiliary-prime proof); signed a selects the positive normalized signed primitive factor of linear log mass with no pure macro covered root. In each selected packet the budget (1) is inherited by its covered subset, so its covered total is o(a). All four cases contradict almost-full coverage. We use the inherited analytic lemmas and finite pure packet certificates at their exact hypotheses; no archive-wide independent reproof, formal verification, or stronger universal claim.

If ALL binary roots satisfy the local bounds and total residual sum_T R_D(T)<=C sqrt(a), A gives bounded a. Exact 2-adic balance then bounds |P|<=a, and classical fixed-component finiteness follows also by elementary compactness: on an infinite fixed-count sequence each component is stationary or divergent after thinning, stationary product would have abundance exactly2, while any remaining positive components increase it beyond2. Thus this entire class is finite, with no global L,K,root count or unit-run length bound assumed. The concrete residual condition counts all five charges, so it does restrict the transfer scale; do not claim the residual hypothesis has been proved in general. A necessary condition on every a-divergent sequence with all local L,K fixed is sum_T R_D(T)/sqrt(a)->infinity for every fixed D. This is not a uniform bound on R_D or the official K.

B. Even without almost-full coverage, any binary root collection of bounded local L,K in which each tree carries a positive five charge anywhere (or contains a vertex bounded by a fixed constant) has uniformly sublinear log root by ../compressed-binomial-factor-rigidity-20261211/PROOF.md. Therefore under (1) its total mass is o(a). Any positive-mass collection of that kind must have excess coefficient cost/sqrt(a)->infinity.

C. In general UPN with fixed hub alphabet containing2 and all split-supplied odd bases, take a fixed odd hub beta^N. Its complete nonhub prime-power root trees telescope to q F(tree) and have even hub-smooth multipliers. Bounded local complexity gives pointwise log q=o(N) by the prior 2-adic protected coset argument (../smooth-cofactor-prime-power-aggregate-20261211/PROOF.md section4, based on Levin-Wang Thm1.13(a), DOI10.1515/crelle-2019-0033). Hence under (1) a selected collection has aggregate mass o(N). If all its nonhub roots satisfy these hypotheses, N is bounded because all direct hub valuations are O(log N) by fixed-prime LTE, so their complete ordinary mass is N log beta-O(log N). More concretely, the compressed exponents h_i,t_i of the own base beta can be treated by a moving-coefficient polynomial in beta^n if such a representation is available; do not claim that the binary t_i in unit-run compression automatically has a beta-power representation for odd beta. No bound on other hub exponents or varying alphabet. This generalizes the fixed-family odd-hub result, not the full UPN conjecture.

## 6. Reproducible checks and limitations

Executed local Python3/SymPy1.14.0 check.py twice, byte-identical output (cmp success). SHA256 check.py 87d1dddb372e83530c16d7d183a4e26ac1bb17fb68140d879549817af6a3b444, check.log 84ef07716c88f6404e3266107ad0de0a5b0ebd965e606cef69c6e392788632c9. Actual counts: 1125 dependent rescalings, 5607 nonzero evaluations compared outside beta, 1541 factor-height controls, 642 short relations (2 zero resultants explicitly NOT used as nonzero), 640 nonzero resultant controls, 694 prime-power divisibilities (83 exponent>=2), 700 compressed moving polynomial evaluations (3220 marked rows), 5 high coefficient rescalings. The latter include beta powers of exponent10000. Synthetic tree labels need not be primes or form actual UPN; tests do not prove analytic asymptotic input. Compact reproducible subset below; full executed script and log retained as separate local files, not claimed that compact subset has full counts. No local Lean/Lake commands found, no kernel/axiom/official checker or submission. Official H2 and R2 children remain unproved in this research. No progress percentage. Single small text addition, no large-ledger overwrite or active import changes; API-equivalent size/path guard, actual checkout guard not run.

Sources:
- https://www.erdosproblems.com/1052
- https://lefttosolve.com/p/Erdos1052.erdos_1052
- https://doi.org/10.1007/s00605-004-0273-0
- https://www.impan.pl/shop/en/publication/transaction/download/product/82332 (Theorem 2.2, p103, text and image checked)
- https://doi.org/10.1515/crelle-2019-0033
- exact official R2 https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean

## Compact exact reproducer

```python
from math import gcd
import sympy as s
X=s.Symbol('X')
def strip(n,b):
    n=abs(int(n)); assert n
    while n%b==0:n//=b
    return n
def primitive(P):
    P=s.Poly(P,X,domain=s.QQ).clear_denoms()[1].primitive()[1]
    return -P if P.LC()<0 else P
count=0
for beta in (2,3,5):
 for d in range(1,5):
  for r in range(d):
   if gcd(r,d)!=1:continue
   for m in (1,2,3,4,5,6):
    for G,_ in s.factor_list(s.Poly(X**(d*m)-beta**(r*m),X))[1]:
     if G.degree()>6:continue
     assert G.degree()%d==0
     for k in (-3,-1,0,2,5):
      P=primitive(G.as_expr().subs(X,X*s.Rational(beta)**(-k)))
      Grev=s.Poly.from_list(list(reversed(G.all_coeffs())),X)
      for n in (0,1,3,6,8):
       t=n-k
       A=P.eval(beta**n)
       B=(G if t>=0 else Grev).eval(beta**abs(t))
       assert (A==0)==(B==0)
       if A:
        assert strip(A,beta)==strip(B,beta)
        count+=1
assert count==5607
print("dependent evaluation comparisons:",count)
```

Full actual replay output:

```json
{"compressed_marked_rows":3220,"compressed_moving_polynomials":700,"dependent_evaluations":5607,"dependent_rescalings":1125,"factor_height_controls":1541,"higher_power_divisibilities":83,"nonzero_resultants":640,"prime_power_divisibilities":694,"short_relation_controls":642,"unbounded_height_rescaling_controls":5,"zero_resultants_not_credited":2}
```
