# Unbounded smooth cofactors, prime-power aggregate mass, and the missing dyadic case

2026-12-11 JST. Status M/C/O: paper proofs using cited unconditional gcd theorems, finite arithmetic regressions, no Lean/kernel/official checker or solved node. Starting shared ledger febcd80f89ed65c90bb28c35d0e4277a607fa387; relevant current and prior reports compared. Exact official R2 blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread. Original problem publicly open. Targeted review, not an archive-wide independent reproof, full lease/official tree audit, or world-priority claim.

Credit ../fixed-polynomial-aggregate-mass-gap-20261211/PROOF.md (blob ec5ffc7c55b4633a5524c2d7feef0a3a175f7bd3) for bounded-cofactor prime aggregate and binary mass gap outside v2(a)=2; ../growing-template-cofactor-20261205/PROOF.md (4c6463a0be1d05bf0e4a86b0910c8af699b5125b) for smooth-cofactor aggregate under positive-real-root restriction; ../aggregate-polynomial-root-mass-20261205/PROOF.md for the common algebraic gcd argument; ../valuation-coset-compressed-forest-20261211/PROOF.md for odd-source pointwise obstruction; ../compressed-binomial-factor-rigidity-20261211/PROOF.md and ../binomial-cyclotomic-factor-classification-20261211/PROOF.md for macroscopic binary prime-root classification. New: prime-power labels, arbitrary fixed polynomial family, unbounded smooth cofactors, nearly-linear small-mass modulus, fixed odd hub exponent bound in general UPN under local coverage, and removal of v2(a)=2 restriction in the single-five binary coverage theorem. All inherited analytic/structural lemmas remain paper-level dependencies.

## 1. Aggregate theorem independent of UPN
Fix rational prime beta, finite set S of rational primes, finite family F of nonzero rational polynomials. Let Q_N(eps) be any collection of prime powers q=p^f, DISTINCT bases p, such that q|beta^N+1, q*c=F(beta^n) for a member F, n>=0 integer, positive integral S-smooth c, and log_beta q<=eps*N. Then for 0<eps<=1 there are fixed C,r>=0 (r an integer) with
  limsup_(N->infty) sum_(q in Q_N(eps)) log_beta q/N <= C eps (1+ln(1/eps))^r.
In particular uniformly sublinear individual log size implies aggregate o(N). The independent-root term is qualitative; no effective rate claimed for it.

Enlarge S by beta and fixed coefficient/denominator primes, nonzero constants, leading coefficients, irreducible-factor discriminants and pairwise resultants, and ramified primes of splitting fields. Fixed bad bases p contribute O(log(N+1)) including multiplicities by LTE for beta^N+1. Factor each F over Q. Outside S each p in its value divides one distinct primitive irreducible integral factor P, since two would divide a fixed resultant. If P occurs with multiplicity k, then f=k f0 and P(beta^n)=+/-p^f0*c0 with integral S-smooth c0. Here p^f0|beta^N+1. All k are bounded by fixed degrees. Constant/monomial factors and finitely many bounded n contribute O(log(N+1)) or less. Thus it suffices to bound the mass for each P of nonzero constant term and q0=p^f0. At each good p all polynomial roots are integral, distinct modulo every place over p, and LC unit.

Independent roots: fix a number field containing all roots. At every place over p some root alpha satisfies beta^n=alpha mod p^f0, since all other factors of P(beta^n) are local units. Thus alpha^(2N)-1 and beta^(2N)-1 vanish with valuation >=f0. Normalized local weights sum to one at each p, so the sum of logarithmic gcds over the finitely many roots dominates aggregate f0 log p. Corvaja--Zannier, Cor.1, DOI 10.1007/s00605-004-0273-0, in Bartolome--Bilu--Luca, Acta Arith.159 (2013) p103 Thm2.2, DOI 10.4064/aa159-2-1, gives o(N) for multiplicatively independent alpha,beta. Its statement and page image were checked. No summation of a pointwise o(N) estimate over a growing number of roots. This independent portion does not require smooth cofactors after the valuation of P has been identified.

Dependent roots: alpha=zeta beta^(u/s), s>=1, u integral, zeta of order m. All conjugate ratios are roots of unity of order dividing sm in a fixed splitting field K. Let t=sn-u>0, eta=beta^n/alpha=zeta^(-1) beta^(t/s). Its field equals Q(alpha), eta is integral. P divides the primitive integral binomial
  beta^max(-um,0) X^(sm)-beta^max(um,0)
by Gauss lemma. Hence q0|beta^(mt)-1. For any fixed prime l!=beta, v_l(beta^(mt)-1)<=C_l+v_l(t) by LTE, including l=2 with a fixed constant. At beta, v_beta(P(beta^n))=v_beta(P(0)) eventually. Therefore c0<=C0*t, and log_beta q0=(deg P/s)t+O(log(t+1)). No bound on f0 or the original cofactor is imposed. The order R=ord_(q0)(beta) divides mt and 2N, and R>=log_beta(q0+1), since q0 divides beta^R-1. So mt/R ranges over a bounded finite set of integers for large t. There is fixed B0 with t|B0*N and t<=C1 eps*N. Each t for a fixed P determines n and its unique prime power outside S.

## 2. Large-prime divisor of t
For any prime ell|t outside a fixed finite exceptional set (include divisors of sm, beta, S, primes ramified in K, and primes dividing r^j-1 for r in S and 1<=j<=[K:Q]), set t=ell*v. Choose zeta0 in <zeta> with zeta0^ell=zeta and eta0=zeta0^(-1) beta^(v/s). Raising to ell is injective on conjugate orbit (ratios have order dividing sm); thus Q(eta0)=Q(eta), degree D=deg P. Both integral norms
  A=Norm(1-eta0), B=Norm(1+eta0+...+eta0^(ell-1))
are nonzero, and AB=P(beta^n)/P(0). Hence their absolute product is p^f0 times an S-smooth integer. The common field for all v,ell is contained in the fixed field K.

At every prime ideal above r in S, the geometric sum defining B is nonzero in the residue field: if eta0=0 it is 1; if eta0=1 it is ell !=0; otherwise a zero would require residue order ell, excluded by ell not dividing r^j-1 for all j<=degree K. Hence |B| is coprime to S. Also A,B cannot share any rational prime p!=ell: at a place of the splitting field above p, some conjugate of eta0 would reduce to 1 and another to an element of order ell. Their ratio has order dividing sm, contrary to ell coprime to sm. This argument includes primes where a root-of-unity order might decrease on reduction, since it still divides sm.

All conjugates have modulus R0=beta^(v/s)>=beta^(1/s)>1. Hence |B| >= ((R0^ell-1)/(R0+1))^D, which exceeds ell^D for sufficiently large ell uniformly in v>=1. If the only non-S prime p were ell, then ell is unramified in K and at any place above ell the geometric sum has valuation 1 if eta0 reduces to 1, and 0 otherwise. In the first case expand at eta0=1+y: constant ell has valuation1, all other terms valuation>=2 (ell odd, unramified); in the second use characteristic ell. Thus v_ell(B)<=D, contradicting the lower bound. Therefore p!=ell for the large ell in question. Since B is coprime to S and |B|>1, it contains all of p^f0 and A is S-smooth. As eta0^(sm)=beta^(mv), Norm(1-eta0) divides (1-beta^(mv))^D as integers. By LTE and smoothness,
  (beta^(v/s)-1)^D <= |A| <= C2*v^D.
Therefore v is bounded by an effectively obtainable constant depending only on P,S,beta. Enlarge the exceptional set to cover all small ell. Either t is supported on this fixed finite set S1, or t=v*ell with v bounded and ell prime outside S1. Enlarge S1 also by primes dividing B0. No dependence on q0 exponent.

## 3. Nearly-linear small-mass modulus
For the S1-smooth part let M be the S1-part of B0*N. Then t|M, t<=C1 eps*N. Let r0=|S1|. For x>=1, the count of S1-smooth integers in [x,2x) is O_S1((1+ln x)^(max(r0-1,0))): fix all but one prime exponent, each bounded O(log x); the last exponent has O(1) choices. Dyadic summation yields
  sum_(d>=x, supp(d) subset S1) 1/d <= C3 (1+ln x)^(max(r0-1,0))/x.
(Empty alphabet handled by d=1.) Taking d=M/t and x=max(1,M/(C1 eps N)) gives sum t <= C4 eps N (1+ln(1/eps))^(max(r0-1,0)), because M<=B0*N; if x=1 use sum of all reciprocal smooth integers finite. In the large-prime case ell|N, ell<=C1 eps*N; at most one distinct ell>sqrt N, all the others sum <=sqrt N log_2 N. Bounded v multiplies by a fixed factor. Therefore sum t=O(eps N+sqrt N log N) in this part. The comparison log_beta q0=O(t), finite polynomial family, bounded multiplicities and independent o(N) part prove section1. Taking eps->0 yields the sublinear-to-total implication for arbitrary subsets.

For PRIME labels f=1, even arbitrary products of evaluations of fixed polynomials at DIFFERENT scales, c*p=prod_i |F_i(beta^n_i)| with c supported on fixed S and all factors nonzero rational with denominators from S, reduce to one factor containing p with smooth rational cofactor; fixed denominators clear. No bound on number of product terms needed. This last variant is not a theorem for arbitrary multivariate sums or arbitrary prime-power multiplicities spread over unbounded product terms.

## 4. General UPN: odd hub exponents under local coverage
General UPN balance prod_(q||n)(q+1)=2 prod q, where q is a full prime-power component, bases distinct. Fix a finite hub alphabet H containing 2 and every odd base whose exponent in the balance is supplied from more than one component's successor; extra hubs allowed. For any nonhub component q=p^f (p outside H), its full exponent is supplied by ONE component. Thus nonhub vertices have unique parent and descend strictly along edges (parent+1 divisible by odd child, parent+1 even). Each row is q+1=M_q prod(children), even integral H-smooth M_q. Complete descendant trees rooted at nonhub factors of an actual odd hub source beta^N+1 are disjoint. Their multipliers telescope to q*F(tree), where F=prod(1+1/q_v) <2 by full UPN balance.

Fix local bounds on leaves and internal rows whose full multiplier differs from 2. Mark leaves, branches, exceptional rows; compress all maximal unary multiplier-2 runs via P=1+V(M prod_child P_child-2), V=2^t. Finitely many fixed polynomials in H-unit coordinates M,V; heights O(N) by telescoping. Empty runs allowed. Every coordinate M has positive 2-adic valuation, every V nonnegative. Under arbitrary algebraic inputs preserving these valuations, each output P is a 2-adic unit by induction: 1+V*(M prod P_child-2) reduces to 1. This property excludes every source-involving exceptional coset in Levin--Wang Thm1.13(a), DOI 10.1515/crelle-2019-0033, as in the predecessor valuation-coset proof: on a connected translate containing an infinite sequence choose an actual rational S-unit point as origin, saturated-lattice monomial parameters. If source z=beta^N nonconstant, write z=z0 Y_1^g after integral coordinate change. At every component of z=-1 take a root Y_1 of -1/z0, a 2-adic unit since beta is odd, other parameters 1. All input valuations preserved; P does not vanish. Thus restrictions of P,z+1 remain coprime Laurent polynomials. Apply the unconditional gcd theorem in these coordinates (clear monomial units), descend to finitely many smaller-dimensional cosets whenever log gcd>=eta*N. Dimension zero would fix N. Since the full q divides both evaluations outside H, log q=o(N) uniformly over bounded-local-complexity trees. This argument does not need q prime, only the complete prime-power supply identity.

Now additionally require each covered root q satisfy c*q=F(beta^n) for fixed polynomial family and c supported on any fixed finite prime set. Section1 turns the pointwise o(N) into aggregate o(N). Entire nonhub root mass of this odd source is N log beta-O(log(N+1)), because the fixed H direct-factor valuations of beta^N+1 are O(log N) by LTE. Consequently if ALL its nonhub root trees meet those local coverage conditions, the odd hub exponent N is bounded. No total root count, total leaf/exception count, cofactor size or other exponents bounded a priori. In an odd-hub exponent-divergent sequence, almost all its ordinary logarithmic root mass is outside the fixed class. Applies to general UPN with arbitrary exponents at nonhub bases, not only to single-five. It does not bound a varying hub alphabet or give general UPN finiteness.

## 5. Single-five binary mass gap now for ALL v2(a)
For exact single-five balance E, fix local L0,K0 and fixed polynomial family with unbounded cofactors supported in fixed S. Cover a binary true ordinary PRIME root p if it meets these local bounds and c*p=F(2^n). Then for some delta>0,A0, every a>A0 satisfies total covered log_2 mass <=(1-delta)*a, WITHOUT the former restriction v2(a)!=2.

For v2(a)!=2, repeat the predecessor fixed-polynomial-aggregate-mass-gap proof section2 verbatim: it uses only the sublinear-to-total implication on covered subsets and the previous compressed-root/irreducible-factor structural lemmas, all unaffected by replacing bounded c with S-smooth c. We do not claim a new independent proof of those inherited structural lemmas. In particular it uses earlier 9-free primitive packet result for high dyadic exponent and bounded v3(u). New case a=4u, u odd. Suppose almost-full coverage along a-divergent sequence. For any fixed eta>0 every covered macroscopic root (log_2 p>=eta*a) has, by inherited theorem, pure tree and value p=U(1) where primitive irreducible U|1+2^a Z^q, q uniformly bounded, LC(U)=2^H. With v2(a)=2 the split Capelli case is impossible (split needs v2(a)=1). By inherited nonsplit classification, p=Phi_m(2^A) with A=a/gcd(a,q), m|2gcd(a,q), and every prime divisor of A dividing m (otherwise p composite). Thus p equals an entire primitive packet of 2^a+1, all odd primes of a divide q. If largest odd prime of a tends to infinity, no covered macroscopic root eventually exists at any fixed eta; aggregate o(a) contradicts near-full coverage.

Otherwise odd support bounded in a fixed finite set S0. Thin so each odd prime exponent is fixed or tends to infinity. At least one exponent of some q0 diverges as u->infinity. Auxiliary-prime lemma for ANY fixed even b (here b=4): for every finite set S0 and odd prime q0 there exist odd r outside S0, r!=q0, and j0>=1 with b*q0^j0=-1 mod r. Indeed enlarge a finite forbidden set by primes dividing b+1 and q0. Choose arbitrarily large j positive multiple of ord_(r^(v_r(b+1)+1))(q0) for all its r!=q0 (only primes not dividing q0); their valuations in b*q0^j+1 equal those in b+1. q0 does not divide it. If all its prime factors were forbidden, value would be fixed, impossible. This elementary lemma needs no Artin conjecture or prime-value assumption.

Use this r outside S0. Delete all fixed-multiplicity primes; for each unbounded exponent choose j_q within ord_r(q)-1 of its maximum, with j_q-1=0 mod ord_r(q) except q0 where choose j_q0-1=j0 mod ord_r(q0). For large sequence points all j_q>=1. Set d=prod q^j_q. Then d|u, d/u>=c>0, M=4d/rad(d)->infinity, M=-1 mod r, so M+1 is composite. Packet Q_d=Phi_(2d)(2^4) has log_2 Q_d=4phi(d)+O(1)>=c'a because odd support fixed. No direct 5 since 4|a.

A macroscopic covered prime in this packet would equal the whole packet (nonsplit attribution and ordinary supply uniqueness), with pure tree and H=4phi(d). Normalize f=Q_d/2^H, x=2^-M. Mobius normalization gives f>1 for positive leading sign, impossible; negative sign gives 1-x<f<1-x+2x^2 for small x. Then pure tree abundance F=1/f <1/(1-x) forces all Mersenne leaf exponents >M. M is even, M+1 composite, so odd prime exponents >=M+3. Partition into upward paths from distinct leaves, each path factor <=(leaf+1)/(leaf-1) by the telescoping inequality (successive labels >=2 previous-1). Hence F<=1/(1-x/3), contradicting f<1-x+2x^2<1-x/3. No such macroscopic covered root, for any fixed eta eventually. Aggregate lemma gives o(a) covered mass in packet of mass >=c'a, contradicting near-full coverage. This proves uniform gap for a=4u and fills missing v2(a)=2. This case is outside literal H2 exclusions but broadens the single-five structural result. In fact fixed-b auxiliary argument works for any fixed even b>=4 with growing u of bounded prime alphabet.

If every binary true root covered, a bounded by gap. Exact v2 balance gives |P|<=a; classical fixed-component finiteness (Subbarao--Warren Thm4 DOI 10.4153/CMB-1966-018-4) implies finite class, without assuming global L,K,X,e bounds. This is a restricted class, not the H2 universal bound. Also for any a-divergent exact E sequence, the covered binary roots with positive five-charge ANYWHERE have total log mass o(a) by prior pointwise theorem and section1. Their total 5-charge is o(a) since sum local log abundances <=ln2. If all charged binary trees covered then X=o(a) (direct v5(2^a+1)=O(log a)). For general single-five odd source the section4 conclusion likewise applies to covered trees. None forces universal coverage or rules out increasing local complexity/multivariate sums.

## 6. Verification and scope
Actual local Python/SymPy 1.14.0 checker run twice, cmp identical. SHA256 check.py c144a6f1cc84b131e09421f8d2f061ec47c96b814ed93f075407f2ee44eeeed5; check.log d110d3b08588c8db84936bdcb33cfa0fa62e1c08dcdcaaf5b3abf1f7fa17c9b5. Counts: 380 norm power-map identities and first-factor divisibilities, 852 exclusions of fixed primes in geometric norm, 9276 LTE tests, 2244 linear smooth-cofactor tests, 294 prime-power order tests (generic scan had exponent-one examples), 4 additional genuine prime-power arithmetic fixtures with exponent>=2 (not full UPN witnesses), 25200 smooth divisor tail controls, 52 fixed-base auxiliary choices/416 bounded shifts, 700 synthetic compressed trees. Arithmetic replays do not prove the analytic gcd theorem or universal perfection. Full local script provided with user response; compact subset reproducer below. No Lean/official checker, submission, official closure, worldwide novelty or completion percentage. This additive report avoids concurrent large-ledger rewrite; single text blob API-equivalent storage check, actual checkout guard not executed.
Sources:
- https://www.erdosproblems.com/1052
- https://doi.org/10.1007/s00605-004-0273-0
- https://www.impan.pl/shop/en/publication/transaction/download/product/82332 (p103, Thm2.2, page image inspected)
- https://doi.org/10.1515/crelle-2019-0033 (publisher HTML Thm1.13(a))
- https://doi.org/10.4153/CMB-1966-018-4
- exact R2 https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean

## Compact reproducer (subset of full local checker)

```python
from collections import Counter
from math import gcd,prod
from fractions import Fraction
from random import Random
import sympy as s
import json
X,Y=s.symbols('X Y');C=Counter()
def vp(n,p):
    n=abs(int(n)); assert n
    v=0
    while n%p==0:n//=p;v+=1
    return v
def strip(n,S):
    n=abs(int(n)); assert n
    for p in S:
        while n%p==0:n//=p
    return n
for b in (2,3,5):
 for d in (1,2,3,4,6,8,9):
  for u in (1,2,3,4):
   for G,j in s.factor_list(s.Poly(X**d-b**u,X))[1]:
    assert j==1 and G.LC()==1
    D=G.degree()
    for ell in (3,5,7,11):
     if gcd(d,ell)!=1 or b==ell:continue
     J=s.Poly(s.resultant(G.as_expr(),Y-X**ell,X),Y).monic()
     assert J.is_irreducible and J.degree()==D
     A=abs(int(G.eval(1)))
     B=abs(int(s.resultant(G.as_expr(),sum(X**i for i in range(ell)),X)))
     assert A*B==abs(int(J.eval(1))) and strip(gcd(A,B),(ell,))==1
     assert vp(B,ell)<=D and (b**u-1)**D%A==0
     C['norm_power_maps']+=1
     for r in (2,3,5,7,11,13):
      if ell==r or any(pow(r,i,ell)==1 for i in range(1,d+1)):continue
      assert B%r!=0
      C['fixed_prime_norm_exclusions']+=1
for b,n,p,f,c,k in [(2,3,3,2,1,1),(5,3,3,2,14,1),(2,9,3,3,19,1),(2,5,11,2,9,2)]:
 q=p**f; assert c*q==(b**n+1)**k and gcd(c,p)==1
 R=int(s.n_order(b,q))
 assert R%2==0 and pow(b,R//2,q)==q-1
 C['genuine_prime_power_examples']+=1
for b in (4,8,16,64):
 for S in [(3,),(3,5,7),(7,11),(5,13,17),(3,7,23,31)]:
  for q0 in S:
   j0=1
   while True:
    cand=[int(p) for p in s.factorint(b*q0**j0+1) if p not in S]
    if cand:break
    j0+=1
   r=min(cand); O={q:int(s.n_order(q,r)) for q in S}
   assert (b*pow(q0,j0,r))%r==r-1
   C['fixed_base_auxiliary_choices']+=1
   for z in range(1,9):
    K={q:2*O[q]+z for q in S}
    J={q:K[q]-((K[q]-1-(j0 if q==q0 else 0))%O[q]) for q in S}
    assert all(1<=J[q]<=K[q] and K[q]-J[q]<O[q] for q in S)
    m=b*prod(q**(J[q]-1) for q in S)
    assert (m+1)%r==0 and m+1>r
    C['fixed_base_divisor_shifts']+=1
print(json.dumps(dict(sorted(C.items())),sort_keys=True))
```
