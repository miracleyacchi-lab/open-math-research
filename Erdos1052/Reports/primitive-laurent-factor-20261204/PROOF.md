# Erdős 1052 — primitive-factor Laurent norms and composite-index compression

2026-12-04 JST. M: mathematical derivation; C: exact executed finite regressions; O: original H2 OPEN. The new result removes the binary arithmetic nonvanishing restriction in the small-denominator Dirichlet compression theorem, including arbitrary composite a and all parity branches. It does NOT bound the actual structural cost uniformly.

## 1. Domain, previous work and precise goal

Use the necessary exact FiveSupport balance
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where a,e>=1 and P is a finite set of distinct ordinary primes outside {2,5}. Ordinary supply uniqueness and strictly decreasing child labels give disjoint complete trees D2,D5. Write h_p=v2(p+1), w_p=v5(p+1), c=v5(2^a+1), X=c+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h, 2^Y<5^X<2^(Y+1). Inherited c<=2. Each complete tree with root p satisfies p F(tree)=2^H5^W, H=sum h,W=sum w,F=prod(1+1/p_v)<2.

Target remains Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, exact saved statement blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. The obligation is a uniform absolute upper bound on a. Starting ledger 6351352afb12bf299c11d0772639fef03d2956cf (1984 lines), source pointer 2af18641bc79b67323f67bc34727402349b5560e, verification instructions bcec3ec0a1c0ed584594f683baf2ca583a594cfb and exact H2 retrieved. Reviewed coupled-transfer, order-weighted resultant, signed primitive charge and cross-source/TWO_STEP_CUT records, and in particular fractional-laurent-norm/PROOF.md blob 57ae7c7709f2fad79fbf483bb774143482ac892a. That concurrent proof gives a fractional Laurent norm and linear denominator cost, but binary full resultant can vanish (actual control a=6,p=13,q=4). Its norm argument and Dirichlet approximation are inherited. The new step selects only an irreducible factor whose value at 1 is divisible by the actual prime, classifies all binary binomial factors, and proves nonvanishing for sufficiently small denominators and aggregate marking errors, independently of the gcd with the exponent. It also gives a degree fraction improvement for both bases. Relevant records reviewed, not a fresh line-by-line reproof of all archived material; no claim of priority over the entire literature.

Public status: https://www.erdosproblems.com/1052 and https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean still open. Graham 1989 DOI 10.1080/00150517.1989.12429544 is squarefree odd-part background, not a theorem for the repeated 5.

Algebraic inputs (standard characteristic-zero results):
- A. Schinzel, Solved and Unsolved Problems on Polynomials, Banach Center Publications 34 (1995), p.149, statement of Capelli's theorem, https://bibliotekanauki.pl/articles/1359644.pdf. In a field K, Z^m-c is reducible iff c is an ell-th power for some prime ell|m, or 4|m and c=-4 b^4 with b in K. Text verified; direct screenshot of this source was unavailable. The usual cyclotomic prime ramification formula is also recorded in Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal (IsCyclotomicExtension.Rat.ramificationIdxIn_eq, and _of_not_dvd), https://leanprover.github.io/hex/docs/Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.html.
- For K=Q(zeta_(2d)), the ramification index above 2 is 2^v2(d) (including 1 when d odd); normalized local valuation v_K(2)=2^v2(d). This follows from the cyclotomic prime-power ramification formula, with odd-conductor part unramified. These inputs are not newly formalized here.

## 2. All irreducible factors of the binary binomial: uniform envelope at 1

Let n,q be ANY positive integers. Put g=gcd(n,q), n0=n/g,q0=q/g and T(Z)=Z^q+2^n. For each d|g with g/d odd define the monic integral block
V_d(Z)=2^(n0 phi(2d)) Phi_(2d)(Z^q0/2^n0).
Then T=prod_d V_d. Write K=Q(zeta_(2d)). Over K each V_d consists of the conjugates of Z^q0-2^n0 zeta_(2d).

### 2.1 Complete irreducibility classification

If q0 is odd OR d is odd, the binomial over K is irreducible by its constant term valuation: for any monic factor of degree l, the valuation of its constant term is l*n0*2^v2(d)/q0, an integer in the normalized K valuation. The coprimality of n0,q0 and the stated oddness imply q0|l. Thus it has no nontrivial proper factor.

If q0 is even and 4|d, then n0 is odd, and the same valuation rules out ell-th powers for every odd prime ell|q0. K contains sqrt(2) and i because 8|2d. Therefore 2^n0 is a square in K, whereas primitive zeta_(2d) is not a square in K: either square root would be a primitive (4d)-th root, and [Q(zeta_(4d)):Q]=2[K:Q]. Hence the binomial constant is not a square. The exceptional -4 b^4 in Capelli is also a square in K since i is in K. Capelli proves irreducibility.

In each of these nonsplit cases, if xi is a root then xi^q0/2^n0 is primitive of order 2d, so Q(xi) contains K. Its degree is q0*[K:Q], showing V_d itself irreducible.

The only remaining case is d=2m with m odd and q0 even (equivalently v2(n)=1 and 4|q for the entire block family). Here n0 is odd. Take lambda=2^((n0-1)/2)(1+i) zeta_m. Then lambda^2=2^n0 i zeta_m^2, whose normalized root of unity is primitive of order 4m. The valuation v_K(lambda)=n0 is coprime to q0/2. Each Z^(q0/2) +/- lambda is irreducible over K by the same constant-term valuation argument. Its root xi again generates K since xi^q0/2^n0 is primitive of order 4m. Their products of all K/Q conjugates give exactly TWO distinct monic irreducible integral factors U_+,U_-, each of degree (q0/2) phi(2d). They are distinct because two conjugates of lambda cannot be negatives of one another: equality of their squares fixes the primitive root and hence the automorphism. Their product is V_d. This proves the entire classification for every n,q without a restriction on composite indices.

### 2.2 A universal bound on each irreducible factor's value

For any such monic irreducible factor U of T, write D=deg U>=1 and N=nD/q, an integer by the degree formulas. All its roots have complex radius 2^(n/q) and normalized 2-adic valuation n/q. Thus |U(0)|=2^N. Its value U(1)>0, since there are no positive real roots and U is monic real.

We prove
**U(1)<9*2^N.**                                             (E1)

In the nonsplit case U=V_d, reciprocity gives U(1)=Phi_(2d)(2^n0). Write d=b*m, b a power of 2, m odd. Mobius inversion yields normalized
U(1)/2^N=prod_(ell|m)(1+2^(-n0 b ell))^mu(m/ell).
Discarding inverse factors and including all positive odd ell gives <=(3/2)/(1-sum_(odd ell>=3)2^(-ell))=9/5.

In the split case d=2m, m odd, taking the norm of 1 +/- lambda and applying Mobius inversion over primitive m-th roots gives
U_+(1), U_-(1) =
prod_(ell|m) (1+2^(n0 ell) +/- chi(ell)2^((n0 ell+1)/2))^mu(m/ell),
where chi(ell)=(-1)^((ell^2-1)/8), with signs fixed separately across the product. Indeed the norm over the two i conjugates and over all ell-th roots uses (1+i)^ell+(1-i)^ell=chi(ell)2^((ell+1)/2) for odd ell. The degree normalization is N=n0 phi(m). The possible normalized factors for v=n0 ell=1 are 1/2,5/2 and their inverses, bounded above by 5/2. For each distinct odd v>=3 put x_v=2^(-(v-1)/2)<=1/2. Both signs 1+/-x_v+x_v^2/2 and their reciprocals are between 1-x_v and 1/(1-x_v). The product of all denominators is bounded below by
(1-1/2)(1-1/4)(1-sum_(odd v>=7) x_v)=9/32.
Thus U(1)/2^N<=80/9<9. This establishes (E1). The envelope applies even to a factor with U(1)=1; only factors divisible by a particular actual prime will be selected later. No primitivity or irreducibility assumption on the original forest polynomial is used.

## 3. Partial Laurent resultant norm (both bases)

Take beta=2 or5 and gamma=7-beta. For one actual complete ordinary-prime tree with root p|beta^n+1 define b_v=v_beta(p_v+1), t_v=v_gamma(p_v+1), W=sum t_v. Fix arbitrary nonnegative integers j_v, J=sum j_v. For beta=2 every h_v=b_v>=1; for beta=5 all cross t_v>=1. Recursively form f_v(Z)=beta^b_v gamma^t_v Z^(-j_v) prod_child f_child-1. Then f(1)=p. Put P(Z)=Z^J f(Z), integral, degree <=J. Optionally collapse all subtrees with no selected mark to their actual constant labels (choose a marked set containing every j>0). The active tree is the ancestor closure of this marked set. Let I be its number of ancestor-closed ideals, including empty (I=1 for empty active tree). Let H0=sum own exponents over the inactive vertices. The full Laurent expansion has I signed terms with (active own exponent sum, marked sum) denoted (H_L,J_L). Coefficients include actual constant inactive children, all coprime to beta. If the active tree is empty, one can simply use the exact constant p and cancellation.

Choose ANY monic integral factor U of T_beta(Z)=Z^q+beta^n for which p|U(1). In the binary case choose an irreducible factor as in section 2, possible since p|T_beta(1). In the five case choose, for g=gcd(n,q), n0=n/g,q0=q/g, d=ord_p(5^n0)/2, the monic block beta^(n0 phi(2d))*Phi_(2d)(Z^q0/beta^n0). Its value at1 is Phi_(2d)(beta^n0), divisible by p by exact order; d|g, g/d odd. In either base the chosen cyclotomic block can be located this way; if it splits in base2 at least one irreducible factor has value divisible by p. In particular when n=ord_p(beta)/2 the index d is g. D=deg U<=q and theta=D/q<=1.

Set R=Res(U,P), integer, with p|R (the polynomials vanish at1 modulo p, or use evaluation at1 on the multiplication determinant modulo U). If R!=0, the following norm bound holds:
**log_beta p <= theta [sum_all |q b_v-n j_v| + q(W log_beta gamma + log_beta I)].** (L*)

Proof: every root xi of U has complex radius beta^(n/q) and beta-adic valuation n/q. Put m=min_L(q H_L-n J_L), S=sum_active max(0,q b_v-n j_v). Each term in P(xi) has normalized beta-adic valuation >=(nJ+m)/q, including inactive constants which are units. Hence v_beta(R)>=D(nJ+m)/q by the resultant product formula. At complex roots the modulus of every term is at most beta^((nJ+S)/q+H0) gamma^W. For inactive constants use exact subtree cancellation p_root<beta^sum b gamma^sum t; inactive subtrees are disjoint and each included at most once per term. Thus |R|<=beta^(D(nJ+S)/q+D H0) gamma^(DW) I^D. Subtract the forced valuation; p is coprime to beta, so log_beta p<=log_beta |R|-v_beta(R). Now S-m<=sum_active |qb-nj|, inactive j=0, obtaining (L*). An inactive whole tree obeys the same inequality directly from R=p^D and cancellation.

For beta=5, P mod2=Z^J (ordinary multipliers even), and every monic U factor of T_beta has odd constant coefficient. Thus the resultant is odd/nonzero for every q and j. This is the inherited mod2 mechanism. The NEW factor theta is phi(2d)/g for the selected block, or half that in the split binary case. It is <=1 and can be substantially smaller. For exact local n and g it becomes phi(2g)/g (or half). No proof of a uniformly favorable scale or gcd is implied.

## 4. Binary nonvanishing without a gcd condition at small denominators

Let beta=2, ordinary p prime, F(tree)<2, and U the selected irreducible factor. If U(1)>p, then U cannot divide P: otherwise the integral quotient (Gauss lemma for monic U) would give U(1)|P(1)=p. Hence R!=0, with no denominator or marking restriction.

Suppose U(1)=p, the only other possibility. Write H=sum b. By section 2,
2^H 5^W=pF(tree)<(160/9)2^N<32*2^N.
Consequently **H<=N+4**. Take arbitrary marked vertices (all j=0 off them), and assume
**8q<=n, sum_marks |q b_v-n j_v|<=n/4.**                  (S)
Then
n J <= q H + n/4 <= q(N+4)+n/4 <= nD+3n/4,
so J<=D. If no positive j then P is constant p and R!=0. If some j>0, a deepest positive-j vertex has only constant descendants, f(1)=its actual positive prime and f(Z) tends to -1 along Z->+infinity. It has a positive real root >1. At any ancestor, a child's positive real root makes f_parent=-1, whereas f_parent(1)>0. Continuity propagates a positive real root >1 to f_root, and hence to P. If U divides P, since deg P<=J<=D, P would be a scalar multiple of U, impossible because U divides Z^q+2^n and has no positive real root. Therefore R!=0.

**This nonvanishing theorem holds for arbitrary positive n, including composite and highly divisible n, with no requirement about gcd(n,q), parity, individual subtree height, or uniqueness of the Laurent minimum.** It does not assert nonvanishing for every q without (S).

Extra all-denominator criteria: if U(1)=p and H<N, then R!=0 even without (S). Collapse exactly the inactive subtrees relative to positive j vertices. For J>0 the constant coefficient of P is contributed by the unique ideal containing all positive marks, namely the entire active tree. Its 2-adic valuation is the active own-height sum <=H. Since |U(0)|=2^N, U cannot divide P. J=0 is constant again. In particular, W>=2 suffices for all binary factor types (since 25>160/9). W>=1 suffices for nonsplit U (since 5>18/5). This proves new all-q subcases even when other factors make the full resultant vanish. In the odd-e H2 branch, inherited a=2s and all prime divisors of s>=41 from primitive-signed-charge Section1, together with F(D2)<3/2, imply the split factor envelope is <3 (all factors except possibly v=1 have v>=41 and sum of x_v<=2^-19), so W>=1 also suffices there. This last strengthening relies on the prior odd-e structural theorem, not used for general small-denominator nonvanishing.

The documented counterexample n=6,p=13,q=4 from the fractional Laurent report lies outside (S), and its selected resultant is indeed zero. We retain it rather than claiming all-q nonvanishing. A synthetic P with full resultant zero and selected factor nonzero is checked in audit.py, not claimed an ordinary prime-tree witness.

## 5. All-index independent Dirichlet compression

Consider ANY nonempty collection of disjoint complete actual binary root trees with roots dividing 2^n+1. Select arbitrary marks. Let K_i be the count in tree i, K=sum K_i, k=max number of distinct marked heights in a single tree. Let A_i=sum unmarked own heights, W_i=sum cross charges, I_i count ideals of ancestor closure of marks, B_i=A_i+W_i log2(5)+log2 I_i, B=sum B_i. Mark only positive heights (all binary own heights positive). Assume K>0. Suppose actual log2(root product)>=n/(2t), t a positive integer. Let Q=4t max(1,K) and M=Q^k. Pigeonhole on the marked distinct heights independently in each tree gives integers 1<=q_i<=Q^k_i<=M and j_v>=0 such that |q_i b_v/n-j_v|<1/Q for every marked occurrence; equal levels use the same j. Off marks j=0. No approximation requirement on unmarked heights.

If n<8M the bound is immediate. Otherwise q_i<=n/8, and total marking error in each tree <n K_i/Q<=n/4 (zero if no marks). Section 4 applies to every tree irrespective of gcd(n,q_i), so (L*) gives, with theta_i<=1,
log2 p_i <= theta_i(q_i B_i+K_i n/Q).
Consequently log2(root product)<=MB+Kn/Q<=MB+n/(4t). The mass hypothesis yields n<=4t MB. Therefore
**n <= max(8M,4t MB).**                                    (G*)
For K=0 exact cancellation gives n<=2t B. All n covered; neither local height bound nor special factorization of n required. This removes the previous binary nonvanishing restriction, not merely changes a constant in the prime-index branch.

For the entire binary forest in exact E, n=a, ordinary root product (2^a+1)/5^c>2^(a-5) by inherited c<=2. Hence for a>=10 t=1 suffices. Small a is automatic, yielding for nonempty D2,K>0
**a <= max(10,8M,4MB), M=(4 max(1,K))^k, B=A+(X-c)log2(5)+sum log2 I_i.** (A*)
The empty forest has 2^a+1=5^c, c<=2, and a=2. K=0 and nonempty use a<=max(10,2B). For any fixed k and actual K<=C_K a^delta, B<=C_B a^theta, C_K,C_B>=1, delta,theta>=0 with k delta+theta<1, (A*) gives the explicit bound
a <= max(10,[max(8,4C_B)*(4C_K)^k]^(1/(1-k delta-theta))).
Thus all parities and arbitrary exponent-prime multiplicities satisfy this conditional finiteness criterion, rather than only the earlier prime/limited-gcd cases. This uses the actual common transfer X. Combine with the previous five-source estimates as needed, without assuming X or the marked/unmarked complexity is uniformly controlled.

## 6. Executed verification

Python/SymPy 1.14.0 audit.py actually executed twice after correcting two script-only issues (math.prod's keyword-only start and comparing different polynomial coefficient domains). Final outputs byte-identical by cmp. File blob 9227bd5c8570d6ae7fcab606e7b7eea4a2d27409, SHA256 f305e30c45697709f50da71b68e7bbc67328ce6bcc6ba79b50f6abae0463905e, commit a5b428b94b082d3cff6bdce7359f477d54662d3c. verification.json blob ee1c8d46f98d1e847b3517613ededf2160d0d35f, SHA256 0eaaa92570d0b96caaa530679e1ff60b5f3db5f56df0660cdd83a8c1738fbace, commit 411630ee857677b085141f44391c790a9f776105. Both remote readbacks match the actual local Git blobs. Counts:
835 independent SymPy binary factorizations (768 grid plus local controls);974 blocks,1037 irreducible factors/envelope/constant-term checks,63 split blocks and signed evaluation identities.46 genuine binary local trees and100 genuine five local trees,154 binary local tests including54 small-denominator tests (5 with positive marked j),385 five tests.537 nonzero partial resultants, divisibility, valuation and norm checks each.3984 degree threshold integer controls. The full-zero actual negative n6,p13,q4 is retained; no actual recovered full-zero example was observed in the sample. One separate synthetic polynomial demonstrates full zero but nonzero selected factor. Counts overlap; local prime trees are not full H2 solutions. These finite checks do not prove the general factorization theorem, which uses the field argument above.

Reproduce:
python audit.py > /tmp/primitive-factor.json
cmp verification.json /tmp/primitive-factor.json

Local Lean/Lake/Elan/leanchecker unavailable (command-v produced no path). No new complete Lean formalization or kernel/axiom acceptance asserted for this theorem. No official checker, submission, assignment/lease change, or old-repository writes.

## 7. Remaining obligation

Original H2 and #1052 remain OPEN. The composite-index nonvanishing obstruction is resolved for the specific small-denominator Dirichlet compression procedure, not for all arbitrary denominator/mark combinations. The remaining core is establishing sufficiently small actual marked/unmarked complexity or another uniform argument excluding diffuse binary forests and unbounded common transfer X. No absolute bound on a,e,X,K,k,B or a new unitary perfect number. The new theorem is an unrestricted-index relative upper bound, not an unconditional global bound on a.
