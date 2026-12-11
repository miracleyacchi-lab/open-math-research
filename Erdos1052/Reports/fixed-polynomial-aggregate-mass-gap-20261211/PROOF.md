# Fixed-polynomial aggregate mass and a uniform binary-source coverage gap (2026-12-11 JST)

Status M/C/O: paper proof; exact finite arithmetic regressions; no Lean verification or official closure. Exact official R3 parent/R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread. Initial shared ledger 719a114e197274fb98da8cddac70e4ad26639de5, including concurrent harmonic hub reports. Targeted review, not archive-wide independent reproof or worldwide priority audit. Public Erdős 1052 and Left to Solve root still open.

Credit ../aggregate-polynomial-root-mass-20261205/PROOF.md (e9f31f101b8412f6e4ac9d96091e399412ebb354) for independent-root aggregate gcd and the earlier positive-real-root restriction; ../growing-template-cofactor-20261205/PROOF.md for bounded/smooth cofactors; ../compressed-binomial-factor-rigidity-20261211/PROOF.md (1dc8231801e21c33186fdfe08fe6ab0d7af2dbee) and ../binomial-cyclotomic-factor-classification-20261211/PROOF.md (97079db68be159e096fb9d48a58f844c2a271aba) for individual macroscopic compressed-root classification; ../flat-packet-order-20261209/PROOF.md (cb988d8f13d90e3f61996348db4bf9d199fd3d52) for the 9-free primitive-packet theorem; ../auxiliary-prime-local-charge-20261205/PROOF.md (b51ac23e6467218860d30ed24e61c018350188e3) for auxiliary-prime existence. New work: arbitrary fixed polynomial families including those without positive real roots; aggregate small-root mass; signed primitive composition attribution; positive uniform mass gap for a covered subset of binary roots, without any bound on global transfer, leaf count, root count or e.

## 1. Aggregate theorem (no unitary-perfect assumption)

Fix a rational prime beta, a finite family F of nonconstant rational polynomials, and C>=1. For N>=1 let R_N(eps) contain DISTINCT primes p!=beta with p|beta^N+1, cp=f(beta^n) for some f in F, n>=0 integer, 1<=c<=C integer, and log_beta p<=eps*N. For 0<eps<=1,
  limsup_(N->infty) (1/N) sum_(p in R_N(eps)) log_beta p <= K sqrt(eps)
with K depending only on F,beta,C. Constant polynomials may be included by discarding their finite prime values. Consequently every sequence of subsets of these prime-value roots with maximum log_beta p/N tending to zero has total log mass o(N). No assumption on factorization or divisor count of N. More generally a fixed exponent theta in (0,1) in place of 1/2 follows with a different constant by the smooth-divisor estimate below. No effective rate is asserted for the algebraic gcd part.

Reduction: clear the fixed rational denominator of f. At large n, the absolute value of every nonconstant primitive irreducible factor exceeds the fixed numerator/denominator constants times C. Two such factors cannot have product a fixed bounded-cofactor multiple of a prime. Thus discard finitely many bounded prime values and work with irreducible f up to scalar. A zero root would give a monomial, hence only bounded prime values outside beta. All remaining f have nonzero constant term.

Independent case: for any root alpha of f multiplicatively independent of beta, all conjugates are independent too. Choose a fixed splitting field and exclude a finite rational prime set containing primes of coefficients, denominators, beta and ramification. At EACH place over an admitted p, some root alpha reduces to beta^n, and p|beta^N+1 implies alpha^(2N)-1 and beta^(2N)-1 vanish there. With absolute local-degree normalizations, summing minima over roots and places accounts for log p at least once. Corvaja-Zannier, Monatshefte Math.144 (2005), Cor.1, DOI 10.1007/s00605-004-0273-0, in the formulation Bartolome-Bilu-Luca, Acta Arith.159 (2013), Thm2.2 p103 (text and page image rechecked this turn), gives
  sum log p <= O(1)+sum_alpha lgcd(beta^(2N)-1,alpha^(2N)-1)=o(N).
This is a common aggregate gcd, not a summation of individual o(N) statements.

Dependent case: fix a root alpha=zeta*beta^(r/s), s>=1,r integer,zeta of order m. Such a description follows from a multiplicative dependence relation. Write t=sn-r>0 (finitely many other n are discarded), gamma=beta^(1/s), eta=beta^n/alpha=zeta^(-1)gamma^t. In K0=Q(alpha)=Q(eta) the norm identity is
  f(beta^n)=f(0) Norm_(K0/Q)(1-eta).
Since eta is integral, the norm is an integer. If f(0)=u/v in lowest terms, its absolute value divides cvp, hence divides a bounded integer times p. For p>Cv it cannot have two absolute integer factors both >Cv.

For any prime ell|t coprime to sm, choose a root of unity zeta0 in <zeta> such that zeta0^ell=zeta; set eta0=zeta0^(-1)gamma^(t/ell). Then eta0^ell=eta. Ratios of conjugates of eta0 are roots of unity of order dividing sm (use the splitting field of X^s-beta and zeta). Raising to ell is injective on that conjugate orbit. Thus Q(eta0)=Q(eta), and
  Norm(1-eta)=Norm(1-eta0) Norm(1+eta0+...+eta0^(ell-1)).
Both factors are integers. All conjugates of eta0 have modulus R=beta^(t/(s ell)); the absolute values of 1-eta0 and (1-eta0^ell)/(1-eta0) at every complex embedding are at least R-1 and (R^ell-1)/(R+1)>=R-1, respectively. If R>Cv+1 both absolute integer norms exceed Cv, contradiction. Therefore t/ell is uniformly bounded for primes ell not dividing sm. This yields the dichotomy: either t is supported on a fixed finite prime set, or t=u0 ell with u0 uniformly bounded and ell a prime. The finite set can be enlarged as needed.

At every admitted good prime, f divides X^(sm)-beta^(rm) over Q, so beta^(mt)=1 mod p. Let R_p=ord_p(beta). Then R_p|mt and R_p|2N. Since log_beta p=(deg f/s)t+O_f(1) and p<=beta^(R_p)-1, R_p>=c_f t for large t. Thus integer k=mt/R_p is bounded and t|2kN. Taking a common multiple B of the finitely many 2k gives t|BN. Also log_beta p is between c_f t and C_f t for large t. For fixed f, t determines n and the evaluation, and at most C prime values occur by the choice of cofactor. All constants are fixed; finitely many discarded prime values cost O(1).

Smooth part: t<=eps N/c_f, t|BN, support contained in fixed S. For 0<theta<1,
  sum_(t<=eps N/c_f) t <= (eps N/c_f)^theta sum_(t|BN,supp(t)<=S) t^(1-theta)
  <= (eps N/c_f)^theta (BN)^(1-theta) prod_(q in S)(1-q^(-(1-theta)))^-1.
Take theta=1/2. Large-prime part: t=u0 ell, u0 bounded, ell outside enlarged S so ell|N. With ell<=eps N/c_f, at most one ell>sqrt N, while at most log_2 N prime divisors are <=sqrt N. Hence sum ell<=eps N/c_f+sqrt N log_2 N, and total mass of this part is O(eps N+sqrt N log N). This proves the theorem (use eps<=1 and sum over finite polynomials). It also proves the uniform small-root-to-total implication for arbitrary subsets, by fixing eps and then taking eps->0.

## 2. New binary-source mass-gap theorem

Let E be exact single-five balance
  (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
with P distinct ordinary odd primes outside 2,5. Assume v2(a)!=2 (this includes both literal R3 branches). A binary true root is an ordinary prime dividing 2^a+1; its full ordinary descendant tree has unique supply. Fix L0,K0, a finite family F of rational polynomials and fixed cofactor cap C. Call a root covered if its LOCAL leaf count <=L0, its LOCAL internal multiplier-not-2 count <=K0 (the literal official convention), and cp=f(2^n) for some f in F, n>=0,1<=c<=C. A branch vertex with multiplier 2 is not in K. Let M(a) be the sum of log_2 p over all covered roots in an actual solution.

Theorem: there are delta>0,A0 (ineffective) depending only on the fixed parameters such that for every actual E with v2(a)!=2 and a>A0,
  M(a)<=(1-delta)*a.
In particular E with every binary true root covered is a finite class. Neither total L,K nor number of binary roots nor X nor e is assumed bounded. The new theorem relies on the previous paper-level compressed-root and cyclotomic factor classification theorems, and the paper-level 9-free packet theorem. No claim of their Lean validation or full historical independent reproof.

Proof by contradiction: suppose a->infty with M(a)/a->1. Entire binary ordinary log mass is log_2((2^a+1)/5^v5(2^a+1))=a+O(log(a+1)) by LTE. Therefore uncovered log mass is o(a). For each fixed eta>0 call p macroscopic at threshold eta if log_2 p>=eta a. Previous compressed-root theorem gives Q=Q(L0,K0,eta) and a cutoff: every covered macroscopic root is pure (all five-charges zero), p=U(1) with primitive irreducible U|1+2^a Z^q, q<=Q and LC(U)=2^H where H=sum_tree v2(v+1). Thus p*F(tree)=LC(U)>p. Every label in its tree grows exponentially. We use exactly this result, not an assumed upper bound on H2.

### 2.1. Unbounded largest odd prime of a

Pass to subsequence with largest odd prime ell->infty. For each fixed eta and all sufficiently large a, ell>2Q+3. Prior classification (section4 of binomial-cyclotomic-factor-classification) uses the power-map from 1+2^(a/ell)Z^q to 1+2^a Z^q and forces a=a0 ell, a0=2s0 odd s0, 2a0|q, with a0<=Q/2. The only unit-value factors at the smaller exponent are signed primitive d=1,- and d=3,+. For the first, p has log_2 p=ell+O(1); purity p<LC rules out the positive-sign form, so at most one p1. For the second, 6|a0 and log_2 p=2ell+O(1); again only the negative-leading-normalized sign can be pure, so at most one p2. These two possibilities are independent of q within the threshold, and labels are distinct. We deliberately do NOT need the previous stronger d1 exclusion or the d3 residue/path conditions. If p2 occurs, combined mass <=3ell+O(1)<=a/2+O(1); otherwise mass <=ell+O(1)<=a/2+O(1). If no macroscopic root occurs the same upper bound holds. The aggregate theorem on remaining covered roots gives limsup M(a)/a<=1/2+K sqrt(eta). Taking eta sufficiently small contradicts M(a)/a->1. No assumption of a bound on prime multiplicity.

### 2.2. Bounded largest odd prime; nonsplit attribution

The alternative has odd support contained in a fixed finite set S along a subsequence. Write a=b u,b=2^v2(a),u odd. For each fixed threshold eta, write g=gcd(a,q)=2^k v, A=a/g, B=q/g, gcd(A,B)=1. Prior irreducible classification: nonsplit factors have U(Z)=Phi_(2^(k+1)d)(2^A Z^B), d|v, except k=1 and B even, where signed factors occur. In a nonsplit prime value p=Phi_m(2^A), every prime divisor of A divides m, since otherwise Phi_m(Y^r)=Phi_m(Y)Phi_(mr)(Y) at Y=2^(A/r)>=2 gives two integral factors >1. Thus Phi_m(X^A)=Phi_(m A)(X); p is an entire primitive packet Q_D=Phi_(2D)(2^b), D|u. Its local cross charge is zero and no direct 5 factor occurs since p ordinary.

If a is odd along a subsequence, all macroscopic roots are already excluded by the previous odd-normalization pure-leaf argument: as A->infty the odd m'=A*d/rad(d) grows, f=p/2^H either >1, or 1-x<f<1-x+2x^2 at x=2^-m'. In the latter case all pure Mersenne leaves have odd prime exponents >=m'+2 and path telescoping gives F(tree)<=1/(1-2x/3)<1/f. Contradiction. Aggregate theorem gives M(a)=o(a).

### 2.3. High dyadic case b>=8

Pass to a subsequence where v3(u) is bounded or tends to infinity; each exponent of q in fixed S is either fixed or tends to infinity after thinning. We find a primitive packet Q_D carrying a fixed positive fraction of a, in which NO covered macroscopic root can occur.

If v3(u) bounded, take D=u/3^v3(u), so D/u bounded below by a positive constant. The earlier 9-free primitive-packet theorem proves positive total five-charge in Q_D for b>=8. Since 4|a, v5(2^a+1)=0. A macroscopic root of Q_D would be nonsplit (v2(a)>=3 prevents the split exception: k=1,B even would force v2(a)=1) and equal the ENTIRE primitive packet by section2.2 and ordinary supply uniqueness. Its pure tree would contradict that positive charge. The 9-free result is an existing paper proof with its all-size residue certificate; not claimed newly formally verified.

If v3(u)->infinity, choose a fixed odd auxiliary prime r outside S such that 2 and -1 lie in <3> modulo r. Existence is elementary: choose even t>0 divisible by the orders of 3 modulo the finitely many primes to be avoided (other than 3). Then B0=3^t-2 is odd, 3 mod4 and 1 mod3, not divisible by any avoided prime. Jacobi (3/B0)=-1. Some prime divisor r has (3/r)=-1, hence even order of 3 and -1 in <3>, and 2=3^t modulo r. This is the earlier auxiliary-prime lemma, now used for a bounded downward shift.

Remove from u the primes whose multiplicities stay bounded. For each remaining q !=3 choose exponent j_q in [v_q(u)-ord_r(q)+1,v_q(u)] with j_q-1=0 mod ord_r(q). For 3 choose j_3 in the corresponding interval with b*3^(j_3-1)=-1 mod r; this exists since b is a power of 2. Eventually all j_q>=1. Set D=prod q^j_q over remaining primes. Then D|u, D/u>=c>0, and m'=b D/rad(D) tends to infinity and is -1 mod r. Thus m'+1 is composite. For a hypothetical macroscopic covered root in this packet, p=Q_D and the tree is pure with H=b phi(D). Put x=2^-m'. Its normalized value f=p/2^H is the Mobius product over rad(D). If leading sign positive then f>1 impossible. Otherwise 1-x<f<1-x+2x^2. All leaves pure Mersenne, h>m'; since m' even, absence of h=m'+1 gives sum of path weights <=x/3 and F<=1/(1-x/3)<1/f. Thus h=m'+1 would have to be prime, contradiction. This argument allows arbitrary depth and root count elsewhere.

In either subcase log_2 Q_D=b phi(D)+O(1) >=c' a for all large a, since S fixed and D/u>=c. The O(1) bound follows from absolute sum of log(1+2^(-m'j)) for odd j>=1. Q_D has no direct 5 factors. For each fixed eta>0, all its covered roots eventually have log_2 p<eta a by above. Aggregate theorem implies covered mass in Q_D=o(a), hence uncovered mass >=c'a-o(a), contradiction.

### 2.4. Signed case b=2 and fixed odd support

Then u->infty with bounded odd support, so m'=u/rad(u)->infty. For odd d define chi(d)=(-1)^((d^2-1)/8),
  S_(d,sigma)(T)=1+sigma chi(d)2^((d+1)/2)T^d+2^d T^(2d),
  F_(d,sigma)(T)=prod_(j|d) S_(j,sigma)(T)^mu(d/j).
Prior classification gives integral signed primitive factors F with LC=2^phi(d), constant1 and roots of modulus 1/sqrt2; the two signs multiply to Phi_(4d)(2T^2). Their values at1 factor the genuine primitive packets in 2^a+1.

New composition identity: put psi_A(T)=2^((A-1)/2)T^A for positive odd A, and decompose A=A_parallel*A_perp where the former contains exactly the prime powers supported on primes dividing d. Then
  F_(d,sigma)(psi_A(T))
  =prod_(c|A_perp) F_(d A_parallel c,sigma chi(A))(T).
Indeed S_(j,sigma)(psi_A(T))=S_(Aj,sigma chi(A))(T). Expand each signed half as product of primitive signed factors and apply Mobius summation. For each prime dividing d a surviving index has exponent exactly v_q(A)+v_q(d); for primes of A not dividing d it can have any exponent between zero and v_q(A). This proves the identity.

In the split irreducible case from prior classification, p=F_(d,sigma)(2^((A-1)/2)), A=u/v odd,d|v, v<=Q. If an odd prime r|A does not divide d, use composition identity with exponent r and T=2^((A/r-1)/2). Both resulting fixed factors of positive degrees exceed 1 for all large a, uniformly over finitely many d<=Q,r in S, since A/r->infty. This contradicts prime p. Thus A_perp=1 eventually, and p=F_(Ad,sigma chi(A))(1), an ENTIRE signed primitive factor at Ad|u. Its 2-charge H equals A phi(d)=phi(Ad) by the leading coefficient. This supplies the missing signed attribution, not just an assertion that p divides a cyclotomic factor.

Select one of F_(u,+)(1),F_(u,-)(1) with normalized value >1. Such a sign exists for large m': use R=rad(u), x=2^(-(m'-1)/2). The normalized signed product is
  f_sigma=prod_(j|R) (1+sigma chi(m'j) x_j + x_j^2/2)^mu(R/j),
  x_j=2^(-(m'j-1)/2)<=x^j.
Choose sigma=chi(m') mu(R); the leading j=1 factor is either 1+x+x^2/2 or (1-x+x^2/2)^-1. The remaining factors are between 1-T and 1/(1-T), T=x^3/(1-x^2); both leading alternatives times 1-T exceed 1 for x<=1/8. The other normalized factor tends uniformly to1 and both signed values exceed1. The selected packet has log_2 value=phi(u)+O(1)>=c'a, since S fixed. The direct five valuation, if any, is O(log a) by LTE; ordinary log mass is therefore >=c'a-o(a).

A covered macroscopic ordinary prime dividing this selected packet cannot be a nonsplit root equal to the whole Q_u (the latter is composite with two factors >1). Nor can it be a split root of a different signed primitive packet, because every ordinary prime has valuation one in the source and no prime can divide two factors. The signed attribution above would force p equal to the selected factor, p>2^phi(u)=2^H, incompatible with p F(tree)=2^H. Thus for each fixed eta no covered macroscopic ordinary root eventually occurs here. Aggregate theorem gives covered mass=o(a), contradicting uncovered mass=o(a).

All possible permitted a sequences have been contradicted; hence the uniform gap follows. If every root is covered, total mass a+O(log a) contradicts the gap for large a. A bounded a implies |P|<=a by v2(E); fixed prime-count finiteness (Subbarao-Warren 1966, Thm4, DOI 10.4153/CMB-1966-018-4, or elementary product compactness proof) yields finiteness. This is a restricted finite class, not an absolute bound on all E.

## 3. Compressed commensurable trees: a concrete finite class

Fix local L0,K0 and coefficient bounds B0,D0. Mark leaves, branches and internal multiplier!=2 rows, compress each unit run of length t_i over mark i. At most 2L0+K0 marks occur. For each binary root separately assume a positive integer scale n and integer j_i,k_i>=0, signed offsets d_i,e_i, with
  h_i=j_i n+d_i, t_i=k_i n+e_i,
  j_i,k_i<=D0, |d_i|,|e_i|,w_i<=B0,
where w_i=v5 of that row multiplier and h_i=v2. The scale may vary independently per root and per solution. Then the actual root evaluates a fixed-family polynomial in 2^n:
  P_i(Z)=1+2^e_i Z^k_i(2^d_i 5^w_i Z^j_i prod_child P_j(Z)-2).
The number of marks and each coefficient choice are fixed finite; rational denominators from signed offsets are allowed. Thus all such roots are covered by Theorem2. In the permitted a domain, requiring every binary root to satisfy this local template condition gives a finite class regardless of e, X, total roots, global leaf/exception counts, or lengths of unit runs. More strongly, for every fixed collection of these template parameters a positive fraction of the binary logarithmic mass of any divergent actual solution must fail the condition. This completes the earlier interrupted total-mass application. No assertion that arbitrary prime trees admit the representation. In particular the unrestricted fixed-e and bounded/unbounded-transfer regimes of H2 are still open; fixed L_p,K_p alone without the polynomial restriction is not sufficient for the aggregate theorem. Both official e parities and sibling 8|e are retained. The v2(a)=2 case is explicitly not needed or claimed in Theorem2.

## 4. Verification

Executed local Python/SymPy 1.14.0 regression twice after normalizing SymPy resultant sign to monic/absolute norm. Outputs byte-identical. Counts: 247 norm power maps with exact factorization and resultant divisibility; 356 dependent prime order controls, 39 bounded-cofactor controls, 10791 smooth divisor sum bounds, 3597 large-prime sum bounds, 108 signed composition identities, 121 positive signed packet values, 316 signed leading sign inequalities, 5 auxiliary prime choices and 690 bounded exponent shifts. These are finite controls, not actual H2 witnesses or a verification of the analytic gcd theorem. Initial raw resultant sign disagreed for X-2 at ell=3; monic normalization and absolute integer norm resolve this software convention; mathematical norm identity uses the true norm. Local check.py SHA256 2adf5f03cb37a20b131b921c0c6e73eeb5699b78b3dc254efa06856d4db70c63; log 012363422930fd8fcf4f112026bd15348fb3ff26eed4b5b3fa7af445e92f8787. Lean/Lake not found locally. No Lean/kernel/axiom/official checker or new submission. No new official node solved. No progress percentage. Standalone text addition only, no historical ledger overwrite or generated bulk data. API-equivalent size/path guard used; actual Git checkout guard not executed.

Sources:
- Corvaja-Zannier: https://doi.org/10.1007/s00605-004-0273-0
- Bartolome-Bilu-Luca: https://www.impan.pl/shop/en/publication/transaction/download/product/82332 (Thm2.2 p103, page image checked)
- Levin-Wang Thm1.13(a) used in inherited compressed-root result: https://doi.org/10.1515/crelle-2019-0033
- Subbarao-Warren: https://doi.org/10.4153/CMB-1966-018-4
- Official problem: https://www.erdosproblems.com/1052
- Official R2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean

## Reproduction (Python/SymPy)

```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import gcd, isqrt, prod
import json
import sympy as s

X,Y=s.symbols('X Y')
C=Counter()
# Monic norm power maps: exact factorization in Q[X], then resultant.
for beta in (2,5):
    for d in range(1,10):
        for n in range(1,5):
            for V,_ in s.factor_list(s.Poly(X**d-beta**n,X))[1]:
                for ell in (3,5,7):
                    if gcd(d,ell)!=1: continue
                    U=s.Poly(s.resultant(V.as_expr(),Y-X**ell,X),Y).monic()
                    assert U.LC()==1 and U.degree()==V.degree() and U.is_irreducible
                    assert s.rem(s.Poly(Y**d-beta**(n*ell),Y),U).is_zero
                    # Direct resultant identities, including cases with zero norm.
                    norm=s.resultant(V.as_expr(),1-X**ell,X)
                    quotient=s.resultant(V.as_expr(),sum(X**i for i in range(ell)),X)
                    assert abs(norm)==abs(V.eval(1)*quotient)==abs(U.eval(1))
                    C['norm_power_maps']+=1

# Rational dependent prime-value factors: order and fixed-cofactor norm restrictions.
for beta in (2,5):
    for den in range(1,4):
        for m in range(1,5):
            for r in range(-2,3):
                F=s.Poly(X**(den*m)-s.Rational(beta)**(r*m),X,domain=s.QQ).clear_denoms()[1]
                for P,_ in s.factor_list(F)[1]:
                    for n in range(0,5):
                        t=den*n-r
                        if t<=0:continue
                        val=int(P.eval(beta**n))
                        if val<=0 or val>10**9:continue
                        for c in range(1,5):
                            if val%c:continue
                            p=val//c
                            if p==beta or p<=2 or not s.isprime(p):continue
                            assert pow(beta,m*t,p)==1
                            R=int(s.n_order(beta,p))
                            assert (m*t)%R==0 and pow(beta,R,p)==1
                            if R%2:continue
                            N=R//2
                            assert pow(beta,N,p)==p-1
                            k=m*t//R
                            assert (2*k*N)%t==0
                            C['dependent_prime_order_controls']+=1
                            ct=int(P.TC())
                            if ct==0 or val%ct:continue
                            norm=abs(val//ct)
                            if p<=4:continue
                            # If ell is coprime to sm, and beta**(t/(ell*den))>5,
                            # both absolute integer norm factors would exceed 4.
                            for ell in s.factorint(t):
                                if gcd(ell,den*m)!=1:continue
                                if beta**(t//ell)>5**den:
                                    assert False, (beta,den,m,r,n,p,c,t,ell,norm)
                                C['large_prime_cofactor_controls']+=1

# Smooth divisor packing, using (1-p^-1/2)^-1<4.
for N in range(2,1201):
    for B,S in [(1,(2,3)),(6,(3,5,7)),(12,(2,3,5))]:
        T=1
        for p in S:
            n=B*N
            while n%p==0:n//=p;T*=p
        ds=list(map(int,s.divisors(T)))
        for e in (2,5,13):
            total=sum(t for t in ds if t*e<=N)
            assert e*total**2<=16**len(S)*B*N*N
            C['smooth_divisor_bounds']+=1
    ps=list(map(int,s.factorint(N)))
    for e in (2,5,13):
        total=sum(p for p in ps if e*p<=N)
        assert e*total<=N+e*(isqrt(N)+1)*N.bit_length()
        C['large_prime_sum_bounds']+=1

# Signed primitive polynomial identities; integer evaluation separately below.
def chi(v):return 1 if v%8 in (1,7) else -1
@lru_cache(None)
def signed(d,side):
    N=s.Poly(1,X,domain=s.ZZ);D=N
    for v in s.divisors(d):
        v=int(v);mu=int(s.mobius(d//v))
        F=s.Poly(1+side*chi(v)*2**((v+1)//2)*X**v+2**v*X**(2*v),X)
        if mu==1:N*=F
        elif mu==-1:D*=F
    P=N.exquo(D)
    assert P.LC()==2**int(s.totient(d)) and P.TC()==1
    return P
for d in range(1,18,2):
    for A in range(1,12,2):
        A_parallel=prod(p**v for p,v in s.factorint(A).items() if d%p==0)
        A_perp=A//A_parallel
        for side in (-1,1):
            F=signed(d,side)
            # Exact monomial substitution with sparse coefficient expansion.
            G=s.Poly.from_dict({(i*A,):c*2**(((A-1)//2)*i) for (i,),c in F.terms()},X)
            R=s.Poly(1,X,domain=s.ZZ)
            for c in s.divisors(A_perp):R*=signed(d*A_parallel*int(c),side*chi(A))
            assert G==R
            C['signed_polynomial_compositions']+=1

def signed_value(d,side):
    N=D=1
    for v in s.divisors(d):
        v=int(v);mu=int(s.mobius(d//v))
        f=1+side*chi(v)*2**((v+1)//2)+2**v
        if mu==1:N*=f
        elif mu==-1:D*=f
    assert N%D==0
    return N//D
for d in range(1,3000,2):
    R=prod(s.factorint(d));m=d//R
    if m<9:continue
    mu=int(s.mobius(R));side=chi(m)*mu
    positive=signed_value(d,side);other=signed_value(d,-side)
    assert positive>2**int(s.totient(d)) and other>1
    C['positive_signed_packet_controls']+=1
for k in range(3,161):
    x=Fraction(1,1<<k);T=x**3/(1-x*x)
    for g in (1+x+x*x/2,1/(1-x+x*x/2)):
        assert g*(1-T)>1
        C['signed_leading_sign_bounds']+=1

# Auxiliary prime and bounded changes in the exponent vector.
for S in [(3,), (3,5), (3,7,11), (3,5,7,11,13,17,19), (3,7,23,31,41)]:
    ell=next(r for r in s.primerange(5,10000) if r not in S and 2 in {pow(3,j,r) for j in range(1,int(s.n_order(3,r))+1)} and int(s.n_order(3,r))%2==0)
    orders={p:int(s.n_order(p,ell)) for p in S}
    assert pow(3,orders[3]//2,ell)==ell-1
    C['auxiliary_prime_choices']+=1
    for k in range(3,49):
        b=1<<k
        t3=next(j for j in range(orders[3]) if (b*pow(3,j,ell))%ell==ell-1)
        for shift in range(3):
            K={p:2*orders[p]+k+shift+i for i,p in enumerate(S)}
            J={p:K[p]-((K[p]-1-(t3 if p==3 else 0))%orders[p]) for p in S}
            assert all(1<=J[p]<=K[p] and K[p]-J[p]<orders[p] for p in S)
            m=b*prod(p**(J[p]-1) for p in S)
            assert (m+1)%ell==0 and m+1>ell
            assert prod(p**(K[p]-J[p]) for p in S)<=prod(p**(orders[p]-1) for p in S)
            C['bounded_divisor_shift_controls']+=1
print(json.dumps(dict(sorted(C.items())),sort_keys=True))
```

Observed identical output twice:

```json
{"auxiliary_prime_choices": 5, "bounded_divisor_shift_controls": 690, "dependent_prime_order_controls": 356, "large_prime_cofactor_controls": 39, "large_prime_sum_bounds": 3597, "norm_power_maps": 247, "positive_signed_packet_controls": 121, "signed_leading_sign_bounds": 316, "signed_polynomial_compositions": 108, "smooth_divisor_bounds": 10791}
```
