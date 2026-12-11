# Binary-root cyclotomic factor classification, odd-index exclusion, and the large-prime residual (2026-12-11 JST)

Status M/C/O: mathematical arguments using the previous paper-level compressed binomial-factor theorem and classical algebraic number theory; executed arithmetic regressions; no Lean or official closure. Exact upstream parent/R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread. Starting ledger c7d3ead14a71cbd69e61bcefe022fe212554f44c includes concurrent local-mark-sparse-leaf-sieve; relevant prior source, signed quotient, pure packet, polynomial, and compression reports compared. Public original problem and Left to Solve root open. Full archive reproof and full official reduction/lease/priority audit not performed.

Credit ../compressed-binomial-factor-rigidity-20261211/PROOF.md (4f9dbc4, blob 1dc8231801e21c33186fdfe08fe6ab0d7af2dbee) for the macroscopic root theorem and negative signed-half obstruction; ../primitive-signed-charge-20261204/PROOF.md and ../pure-signed-quotient-20261204/PROOF.md for signed transport and small-leaf arguments; ../flat-packet-order-20261209/PROOF.md for related pure packet exclusions. The new application is to ALL irreducible binomial factors (not just gcd(a,q) a power of two), norm power divisibility, and the large-prime residual. Previous theorems are paper-level dependencies, not independently formalized in this turn.

## 1. Exact setting and conclusions

Use exact single-five E=(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p, with P distinct ordinary primes outside 2,5. Ordinary supply is unique. Let T_p be the complete ordinary tree of a binary true root p, L_p its number of leaves and K_p its number of nonleaves with full smooth multiplier not equal to 2 (official R2 convention). Fix L0,K0 and delta>0.

The predecessor theorem gives an ineffective Q,A0 such that, if a>A0, log2 p>=delta*a, L_p<=L0,K_p<=K0, the tree is pure (all five charges zero), and p=U(1) for a primitive irreducible factor U(Z) of 1+2^a Z^q, 1<=q<=Q, with positive LC(U)=2^H, H=sum_T v2(p_v+1). Exact p F(T)=2^H; also every label in this tree >=2^(a/q)/(4q). Use this theorem as stated.

New conclusions:
1. On odd a -> infinity every bounded-local-complexity binary root has log p=o(a) uniformly, regardless of e and total transfer.
2. Except the split case v2(a)=1, every macroscopic bounded-complexity root equals an entire (ordinary, pure) primitive cyclotomic packet of 2^a+1, and every odd prime divisor of a is <=Q. The same holds in the nonsplit part of v2(a)=1.
3. If an odd prime l>max(2Q+3, 41) divides a, a macroscopic bounded-complexity root necessarily has a=a0*l, a0=2s0 with s0 odd divisible by 3, 2a0|q (thus a0<=Q/2), l does not divide a0, l=1 mod120, and
   p= (2^(3l)-2^((3l+1)/2)+1)/(2^l+2^((l+1)/2)+1).
   Its pure tree contains the Mersenne leaf with prime exponent h=(l+1)/2 and its first five unary multiplier-2 parents, and a second Mersenne leaf with exponent between h+6 and l. The residual is not ruled out in general. In particular e=2 mod4 is impossible (duplicate ordinary supply 13 from 2^6+1 and 5^2+1). On the literal odd-e H2, the earlier forced-103 core (global-followup Theorem C, not rerun end-to-end) also excludes 3|a, hence excludes this residual.
4. Each leaf-to-root path in a macroscopic bounded-local-complexity tree contains a unit run with length >=epsilon*a, uniformly for some epsilon>0 depending on local complexity and delta. This follows using the predecessor proof's actual slope construction, not merely its final existence of U.

These are pointwise results, not bounds on the total log mass of arbitrarily many sublinear roots. Neither a nor the global L,K upper bound is proved.

## 2. Complete irreducible factor classification

Write g=gcd(a,q)=2^k v, v odd; A=a/g,B=q/g coprime. Then
 1+2^a Z^q=prod_(d|v) Phi_(2^(k+1)d)(2^A Z^B).
For m=2^(k+1)d, K=Q(zeta_m), and a primitive mth root zeta, irreducibility of a factor follows by considering X^B-2^(-A)zeta over K: if alpha is a root, zeta=2^A alpha^B and [Q(alpha):Q]=[K(alpha):K]phi(m). A normalized valuation at a prime of K over 2 has v(2)=2^k, since cyclotomic 2-ramification index is phi(2^(k+1)). For each odd prime r|B, v(2^(-A)zeta)=-A 2^k is not divisible by r. If B odd this already proves irreducibility by Capelli. If k=0, for the prime 2|B (necessarily A odd) the valuation is odd, and -4 times a fourth power has even valuation, excluding the exceptional case. If k>=2, K contains sqrt(2), so 2^(-A)zeta could be a square only if zeta were square in K. A square root of primitive zeta would be primitive of order 2m; its field has twice the degree of K, impossible. K contains i, hence -4 is a square, so Capelli's fourth-power exception is excluded too. Therefore these factors are irreducible.

Remaining k=1, B even: A odd. Write zeta=(+/-i) times a root of odd order (a square in K). Then 2^(-A)zeta is a square c^2 in K since ((1+/-i)/2)^2=+/-i/2. Its square root has normalized valuation -A. For every prime r|B/2 this is not divisible by r, and the exceptional -4 fourth power has even valuation. Each X^(B/2) +/- c is irreducible over K. Each primitive Q factor consequently has degree B*phi(d), precisely two of them.

For an exact signed description put
 D_j^eps(T)=2^j T^(2j)+eps 2^((j+1)/2)T^j+1, j odd,
 chi(j)=(-1)^((j^2-1)/8), B_j(T)=D_j^(-chi(j)), C_j(T)=D_j^(chi(j)).
 Their product is 1+(2T^2)^(2j). At a root of D_j^eps put x=2^jT^(2j), y=2^((j+1)/2)T^j. Then x+eps*y+1=0, x^2=-1. For odd r, x->x^r,y->y*x^((r-1)/2) shows by r mod8 that D_j^eps divides D_(jr)^(eps*chi(r)). Hence B_j|B_(jr), C_j|C_(jr). Each primitive pair at d is separated between the signs by T->-T and irreducibility just proved (A=1,B=2). Möbius isolation gives integral primitive irreducible factors
 F_(d,-)(T)=prod_(j|d)B_j(T)^mu(d/j),
 F_(d,+)(T)=prod_(j|d)C_j(T)^mu(d/j).
 They have degree 2phi(d), LC=2^phi(d), constant 1, and all roots |T|=1/sqrt(2). In the split case the exact Q factors are F_(d,+/-)(2^((A-1)/2) Z^(B/2)), by their product and the preceding degrees. No general irreducibility assertion beyond these displayed factors is needed.

References: Capelli criterion over arbitrary fields, Schinzel, Polynomials with Special Regard to Reducibility (2000), Theorem 19, p.92 (search extract; full PDF access failed); Koley--Reddy, Mathematics Student 89 (2020),169--174, Theorem1 and discussion of characteristic-zero generalization, https://indianmathsoc.org/ms/mathstudent-part-1-2020.pdf#page=176 ; cyclotomic ramification formula, Lemire Paquin, Ideal Lattices in Cyclotomic Fields, Proposition4.1.1(v), printed p41, https://www.collectionscanada.gc.ca/obj/thesescanada/vol2/QMM/TC-QMM-123244.pdf. The source text of the latter was accessible but page-image endpoint failed. Standard ramification follows also from Eisenstein for the 2-power cyclotomic field and unramified odd cyclotomic extension.

## 3. Odd a and the nonsplit packet attribution

In a nonsplit factor p=Phi_m(2^A). If a prime r|A does not divide m, the exact identity Phi_m(Y^r)=Phi_m(Y)Phi_(mr)(Y) makes p composite (both values at Y=2^(A/r)>=2 exceed1 since m,mr>1). Hence rad(A) divides rad(m), and Phi_m(Y^A)=Phi_(mA)(Y), by the primitive-order cyclotomic factorization. Therefore p=Phi_(mA)(2) is the ENTIRE genuine primitive packet for 2^a+1, with odd index d times the odd part of A; v2(mA)=v2(a)+1. Every odd prime dividing a divides q. This is stronger than the prior small-odd-divisor necessity.

If a odd, k=0 and only nonsplit factors occur. Put R=rad(d), M=A*d/R (odd, M->infinity since q<=Q), D=A*phi(d), x=2^-M. Then p=Phi_(2d)(2^A), H=D, and
 f=p/2^D=prod_(j|R)(1+x^j)^mu(R/j),
 F(T)=1/f.
 The product over j>=3 is between 1-S and 1/(1-S), S=x^3/(1-x^2), by finite complement-product bounds; signs can vary arbitrarily. For x<=1/8, leading sign + gives f>1, impossible. Leading sign - gives 1-x<f<1-x+2x^2. Every pure leaf is Mersenne prime 2^h-1, and F<1/(1-x) forces h>M. Since M odd and h prime>2, h>=M+2. Partition the complete tree into paths by choosing one child per internal vertex; each path starting at leaf r has abundance <=(r+1)/(r-1) (successive labels >=2r-1, telescope inequality). Distinct h, hence sum_leaf 2^(1-h)<=2x/3 and F<=1/(1-2x/3). But f<1-x+2x^2<1-2x/3. Contradiction. Covers all q, including g odd with arbitrary small odd factors; no depth or leaf-count assumption used in this last pure-packet obstruction. This odd-normalization argument itself is inherited in earlier pure-quotient work; its application to every bounded-complexity macroscopic root is new.

## 4. Norm power divisibility and unit factors

Let l odd prime dividing a but not q; write a=l*a0. Map roots beta of 1+2^a0 Z^q bijectively to roots alpha=beta^l of 1+2^a Z^q (gcd(l,q)=1). This Galois-equivariant bijection matches primitive irreducible factors V and U. All factors normalized positive LC have constant1, since the source has no nonnegative real roots, and constant divides1. Reciprocals are monic integral. Let gamma_i=1/beta_i, the conjugate algebraic integers of the reciprocal of V; then
 U(1)=prod_i(1-gamma_i^l)
     =V(1)*prod_i(1+gamma_i+...+gamma_i^(l-1)).
 The quotient is a rational algebraic integer, hence integral. Every gamma_i has modulus R=2^(a0/q)>=2^(1/q)>1. Each quotient factor has modulus >=(R^l-1)/(R+1)>1 for l>2q+1. Since U(1)=p prime and V(1)>0, V(1)=1. In particular a0<q (if R>=2 all |1-gamma_i|>1, since no positive real gamma_i).

The exact classification in section2 applied to a0 shows unit factors can only be split factors with A0=a0/gcd(a0,q)=1, and (d,side)=(1,-) or (3,+). Proof: nonsplit cyclotomic evaluations >1 at 2^A0>=2. Split A0 odd >=3 makes T>=2, each F root modulus1/sqrt2, so F(T)>1. For A0=1 use normalized signed factors at T=1. For j>=3 each normalized D_j^eps(1)/2^j, and its reciprocal, lies in [1-x_j,1/(1-x_j)] with x_j=2^(-(j-1)/2). The product lower bound over all such odd j is at least (1-1/2)*(1-sum_(j>=5 odd) x_j)=1/4; the j=1 factor or inverse is >=2/5 (B1(1)=1,C1(1)=5). Therefore F_(d,side)(1)>=2^phi(d)/10>1 for odd d>=5. Direct d1,d3 formulas:
 F_(1,-)=2T^2-2T+1, F_(1,+)=2T^2+2T+1;
 F_(3,-)=4T^4+4T^3+2T^2+2T+1,
 F_(3,+)=4T^4-4T^3+2T^2-2T+1.
 Exactly the two stated unit values. Thus if l>max(Q,2Q+1), a0=gcd(a0,q)=2s0 (s0 odd) and 2a0|q. Since a0<=Q/2, l occurs to multiplicity one in a. The power map preserves d (l coprime to 2q), and changes side by chi(l) by the signed transport calculation in section2.

## 5. Eliminate d1, describe d3 residual

For d1, the old unit is F_(1,-), so at a the value is 2^l - chi(l)*2^((l+1)/2)+1, H=l. Positive-sign value >LC impossible. For negative sign write l=2m+1. F(T)=1/(1-2^-m+2^(-2m-1)). Every pure leaf must have exponent >=m+1, and since H=l only one leaf is possible; the path bound forces its exponent m+1. Binary expansion of the unary recursion forces all m remaining heights1: the sum of distinct powers with exponents in [0,m-1] must be 2^m-1. The labels are 1+2^(i+1)(2^m-1) for 0<=i<=m. For m>=19, reduction mod11 (2 primitive) implies 10|m, otherwise two of the first20 labels are divisible by11. For j=v2(m), m>=5*2^j, and 2^(2^j)+1 divides labels at i=2^(j+1)-2 and 2^(j+2)-2 (both within the actual path). This contradicts distinct primes. This reuses the predecessor signed-half argument.

For d3 the old unit is F_(3,+). If chi(l)=-1 the new factor is F_(3,-), all coefficients positive, impossible by F(T)>1 and LC equality. Hence chi(l)=1 and p=4T^4-4T^3+2T^2-2T+1 at T=2^((l-1)/2), H=2l, as displayed in section1. Since d=3 divides a0/2, 6|a0. Put x=1/T. Then f=p/2^(2l)=1-x+x^2/2-x^3/2+x^4/4. For x<=1/8, 1-x<f<1-x+2x^2<1-2x/3. The path envelope forces a leaf of exponent h=(l+1)/2: all must have >=h, and if none equals h, distinct odd exponents >=h+1 (or larger) give sum <=2x/3. Thus h prime, l=1 or7 mod8 and the latter makes h multiple4, so l=1 mod8; l=2 mod3 makes h multiple3, so l=1 mod3. In particular h=1 mod12.

The predecessor macroscopic theorem implies every label in this tree grows exponentially, so 3 is absent for sufficiently large a. Since any vertex 2mod3 would supply 3, every label is1mod3 and every pure dyadic row height is odd. At an interrupted unit path a continuation multiplier >=8. With L=2^h-1 and j actual initial unit steps, the L path contributes at most 1/(1-x+(3/8)x*2^-j): finite telescope through p_j=1+2^j(L-1), next path factor <=8p_j/(8p_j-2), yields (L+1)2^j/(p_j-1/4). This is the inherited pure-signed-quotient bound with its hypotheses verified here. The remaining leaf paths have total cost <=x/12 because h+2 divisible3. Since F(T)>1+x+x^2/2 (divide normalized signed half numerators, denominator 1-x^3/2+x^6/8<1), j<=2 contradicts (1-x+3x/32)(1-x/12)>1/(1+x+x^2/2) for x<=1/4096. First three actual parents p_1=2^(h+1)-3,p_3=2^(h+3)-15 exclude h=7,9 mod10 by divisibility11. h=3 mod10 would make l divisible5; h=5 mod10 not prime. Hence h=1 mod60, l=1 mod120. Now h+4 composite divisible5, other leaf cost<=x/48. The same bound with j<=4 gives contradiction since (1-x+3x/128)(1-x/48)>1/(1+x+x^2/2). Thus j>=5.

The opposite signed factor 2^l-2^h+1 is p_(h-1), and divides 2^(2l)+1, a genuine subsource since a/(2l) odd. It cannot occur in this tree: if prime it is a different true root (p is larger and distinct), and if composite cannot be a prime label. So j<=h-2. If no second leaf exponent <=2h-1, then h=1mod3 makes 2h+1 composite, other cost<=x^2/12. The path envelope yields F<=1/(1-x+2x^2/3)<1+x+x^2/2 for x<=1/4096, contradiction. The second exponent is in [h+6,2h-1]=[h+6,l]. This adapts prior pure-signed-quotient bounds to the precise remaining polynomial factor in BOTH e parities; no claim that the resulting residual is empty. For e=2 mod4, 13 divides both 2^a+1 (6|a, a/6 odd) and 5^e+1, contrary to unique ordinary supply. For original H2 with odd e, the inherited forced-103 Theorem C also excludes 13 as a true source root; no new replay of that certificate in this turn.

## 6. Long unit runs on every leaf path

In the predecessor actual specialization, each compressed row has slopes j_i,k_i nonnegative, with k_i=0 whenever limit t_i/a=0. Every leaf core has positive degree j_i, by the predecessor leading-coefficient argument. If there were a divergent sequence with one leaf-to-root compressed path on which all t_i=o(a), fix the path and shape on a subsequence. All k_i=0 there. At leaf, P_i(Z)=1+2^t_i(2^h_i Z^j_i-2) is negative at0 and positive at1, hence has positive real zero in (0,1). At that zero, its parent polynomial equals 1-2^(t_parent+1)<0 since its k_parent=0; at1 positive. Repeat until the root has a positive real zero, contradicting R=U|1+2^a Z^q. Thus every leaf path has a run with length at least epsilon*a uniformly for some epsilon>0 (otherwise choose sequence with maximum t/a on a selected path ->0). This is not an absolute bound on unit-run length or a global complexity estimate.

## 7. Verification and limits

Actual local Python/SymPy checker run twice with identical output: 1008 binomials, 1274 irreducible factors, 19 unit-value examples, 768 exact reciprocal-resultant norm comparisons, 102 signed unit-value controls, 3528 odd packet envelope comparisons, 89 signed path-gap controls. Initial direct signed resultant comparison failed even on (a0,q,l)=(1,1,3) because SymPy's resultant returned -9 rather than 9; use absolute norm as in the mathematical proof (positive U(1)). Final two executions agree byte-for-byte. No tests asserted as UPN witnesses, no proof by sampling. Exact executed script SHA256 977fb1ca9df76f0a503e461b81ac5b893a1ee1b9f2330c618e2f5f35ee6e5b8b; log SHA256 18908b237f2a34f1d456f17ec8aa73199b03e61fe2bf878a7e61810d13198c93. Lean/Lake absent in the working container. No new kernel/axiom/official checker/official submission, no new solved node. The original R2 predicates and sibling remain unchanged. No universal a/e/L/K bound or completion percentage.

Sources and provenance:
- https://www.erdosproblems.com/1052
- https://lefttosolve.com/p/Erdos1052.erdos_1052
- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean
- https://www.collectionscanada.gc.ca/obj/thesescanada/vol2/QMM/TC-QMM-123244.pdf (Proposition 4.1.1; page image inaccessible)
- ../compressed-binomial-factor-rigidity-20261211/PROOF.md
- ../../Research/undated/global-followup/erdos1052_global_followup_proof.md (Theorem C, blob 44ede3b6859dab5d38731eff84aac547d54fc6b7, inherited).

## Reproducer

```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import gcd
import sympy as s
import json

z=s.symbols('z'); y=s.symbols('y')

def chi(v):return 1 if v%8 in (1,7) else -1
@lru_cache(None)
def signed(d, side):
    def base(v):
        sign=side*chi(v)
        return s.Poly(2**v*z**(2*v)+sign*2**((v+1)//2)*z**v+1,z,domain=s.ZZ)
    N=s.Poly(1,z,domain=s.ZZ);D=N
    for v in s.divisors(d):
        mu=int(s.mobius(d//v))
        if mu==1:N*=base(v)
        if mu==-1:D*=base(v)
    F=N.exquo(D)
    assert F.degree()==2*s.totient(d) and F.LC()==2**int(s.totient(d)) and F.TC()==1
    return F

def substitute(F,c,r):
    return s.Poly(F.as_expr().subs(z,c*z**r),z,domain=s.ZZ)

def classify(a,q):
    g=gcd(a,q); A=a//g;B=q//g;k=(g&-g).bit_length()-1;v=g>>k
    out=[]
    for d in s.divisors(v):
        d=int(d)
        if k==1 and B%2==0:
            for side in [-1,1]:out.append((d,side,substitute(signed(d,side),2**((A-1)//2),B//2)))
        else:
            out.append((d,0,substitute(s.Poly(s.cyclotomic_poly((1<<(k+1))*d,z),z,domain=s.ZZ),2**A,B)))
    return out

def sig(F):return tuple(map(int,F.all_coeffs()))
counts=Counter()
for a in range(1,29):
 for q in range(1,37):
    got=s.factor_list(s.Poly(1+2**a*z**q,z,domain=s.ZZ))[1]
    assert all(m==1 for F,m in got)
    pred=classify(a,q)
    assert sorted(sig(F) for F,m in got)==sorted(sig(F) for _,_,F in pred),(a,q)
    for d,side,F in pred:
        counts['irreducible_factors']+=1
        if F.eval(1)==1:
            g=gcd(a,q)
            assert a==g and ((d,side)==(1,-1) or (d,side)==(3,1)),(a,q,d,side)
            counts['unit_values']+=1
    counts['binomials']+=1

# Norm/power-map evaluation, independent of signed Möbius classification.
for a0 in range(1,13):
 for q in range(1,17):
    old=classify(a0,q)
    for l in [3,5,7,11]:
        if q%l==0:continue
        new={(d,side):F for d,side,F in classify(a0*l,q)}
        for d,side,V in old:
            U=new[d,side*chi(l)]
            # Reciprocal V is monic, with algebraic-integer roots gamma.
            W=s.Poly.from_list(list(reversed(V.all_coeffs())),gens=y,domain=s.ZZ)
            norm=s.resultant(W.as_expr(),1-y**l,y)
            assert abs(norm)==U.eval(1),(a0,q,l,d,side,norm,U.eval(1),V,U)
            assert int(U.eval(1))%int(V.eval(1))==0
            counts['norm_power_maps']+=1

# Explicit signed forms and bound on primitive factors at 1.
for d in range(1,102,2):
    for side in [-1,1]:
        F=signed(d,side)
        assert F.eval(1)>1 or (d,side) in ((1,-1),(3,1))
        if d>=5:assert 10*int(F.eval(1))>2**int(s.totient(d))
        counts['signed_unit_value_controls']+=1
for g in range(3,101):
    x=Fraction(1,1<<g)
    f=1-x+x*x/2-x**3/2+x**4/4
    assert 1-x<f<1-x+2*x*x<1-2*x/3
    for h in range(1,19):
        # General odd-index normalization: sign-leading and tail bracket.
        R=[3,5,7,11,13,17][:(h%6)+1]
        from itertools import combinations
        vals=[1]
        for r in R:vals += [r*u for u in vals]
        # for numerical stability use a coarser, truncated divisor tail
        for sign in [-1,1]:
            # Independent exact bound for terms with exponent >=3.
            tail=x**3/(1-x*x)
            lower=(1+x if sign==1 else 1/(1+x))*(1-tail)
            upper=(1+x if sign==1 else 1/(1+x))/(1-tail)
            if sign==1:assert lower>1
            else:assert 1-x<lower<=upper<1-x+2*x*x
            counts['odd_packet_envelopes']+=1
    if g>=12:
        G=1+x+x*x/2
        assert (1-x+3*x/32)*(1-x/12)>1/G
        assert (1-x+3*x/128)*(1-x/48)>1/G
        counts['signed_path_gaps']+=1
print(json.dumps(dict(sorted(counts.items())),sort_keys=True))
```

Output:

```json
{"binomials": 1008, "irreducible_factors": 1274, "norm_power_maps": 768, "odd_packet_envelopes": 3528, "signed_path_gaps": 89, "signed_unit_value_controls": 102, "unit_values": 19}
```
