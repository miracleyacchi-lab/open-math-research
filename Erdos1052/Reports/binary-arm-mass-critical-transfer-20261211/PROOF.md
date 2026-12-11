# Binary arm mass at critical transfer and protected terminal exceptional trees (2026-12-11 JST)

Status M/C/O: paper-level arguments and executed finite arithmetic regressions, not Lean-verified or an official solution. Shared ledger initially read at blob cf8c2045cb2be85975f9c9df36b09ffc7059eaad; relevant prior divisor packing, pure quotient, local charge, path cofactor and low-leaf records compared. Exact official R3 parent/R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread. Individual Left to Solve target page inaccessible in this turn. No claim of exhaustive independent reproof of historical archive, full official tree/lease audit, or worldwide priority.

Credit ../sparse-trinomial-mass-20261211/PROOF.md for the pure-arm sparse quotient estimate and Brun--Titchmarsh mass argument, ../aggregate-polynomial-root-mass-20261205/PROOF.md and ../growing-template-cofactor-20261205/PROOF.md for fixed-polynomial mass methods, ../simple-arm-residue-high-dyadic-20261211/PROOF.md for the mixed arm classification t<=2 and the 20 primitive-root primes, ../valuation-coset-compressed-forest-20261211/PROOF.md for the valuation-preserving torus descent, and ../fixed-alphabet-small-leaf-terminal-exception-20261211/PROOF.md for the terminal child-return inequality. New contribution: elementary moving-weight mixed-arm bound combined with fixed-weight common-gcd estimates at the critical scale X=O(sqrt(a)), and protected terminal nonregular trees with arbitrary unit runs. This is not an unconditional upper bound on a, e, L or K.

## 1. Exact setting
E=(2^a+1)(5^e+1)prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p, a,e positive, P distinct primes outside {2,5}. Unique ordinary supply gives disjoint complete forests D2,D5. Let X=v5(2^a+1)+sum_{p in D2}v5(p+1); then X<=e. A simple tree consists of one leaf x=2^h5^w-1 and a path p_i=1+2^i(x-1), i=0,...,t. The true root p=p_t in D2 divides 2^a+1. Complete trees are disjoint; all labels are distinct ordinary primes.

## 2. Mixed-arm total mass at the square-root transfer scale
If w>=1, reduction mod5 gives p_i=1-2^(i+1), so t<=2 (i=3 forbidden). Put k=h+t, C=2^(t+1)-1 in {1,3,7}; p=2^k5^w-C, C<2^k, p>2^k. Write a=uk+r, 0<=r<k. Since p|2^a+1 and p>=4*2^k+1, u>=1. Multiplication by 5^(uw) modulo p yields
 p | N=C^u 2^r+5^(uw).
With z=N/p>0, z<=C^u+5^(uw). Reduction of zp=N modulo 2^r gives
 2^r | Cz+5^(uw) <= 7 C^u+8*5^(uw) < 16*2^(3uw).
Thus r<3uw+4; since p>2^k and p<=N<2^(3uw+r+1), k<6uw+5. Consequently
 k^2<6aw+5k, k<5+sqrt(6aw),
 log2 p <5+sqrt(6aw)+3w.                    (A)
This is elementary, no estimate for moving multiplicative bases invoked.

For fixed W>=1 and t=0,1,2, all ordinary roots of this form with w=W divide BOTH 2^(2a)-1 and 5^(2aW)-C^(2a). Indeed from 2^k5^W=C modp, raise to 2a. Primes dividing C cannot be such roots (as C=3 or7, a common factor would divide 2^k5^W); p=2,5 excluded. The bases 2 and 5^W/C are fixed multiplicatively independent positive rationals. Corvaja--Zannier, Corollary 1 (2005, DOI 10.1007/s00605-004-0273-0), as stated in Bartolome--Bilu--Luca, On the exponential local-global principle, Acta Arith. 159 (2013), p.103 Theorem 2.2 (https://doi.org/10.4064/aa159-2-1), gives log gcd outside the fixed primes of the two power differences=o(a). The page image and theorem text were checked. Taking the product of distinct roots *before* applying the theorem gives aggregate log mass o(a) for every fixed finite set of weights. It is not a sum of uncontrolled pointwise little-o terms.

For all mixed simple roots with w>W0, let r0 denote their count. Their leaf weights sum to at most X, and r0<=X/(W0+1). Cauchy--Schwarz and (A) imply
 sum log2 p <= 5r0+sqrt(6a*r0*X)+3X
 <= 5X/(W0+1)+sqrt(6a)*X/sqrt(W0+1)+3X.
For every sequence a->infinity with X<=C0 sqrt(a), the limsup of the total mixed-simple log mass divided by a is <=sqrt(6)C0/sqrt(W0+1), since the bounded-weight mass is o(a). Let W0->infinity after taking limsup. Hence total mixed-simple log mass=o(a). No bounded weight, root count, tree depth or effective rate assumption. Independently, if all mixed simple weights are bounded by a fixed W0, the same o(a) conclusion holds without the transfer hypothesis. In any sequence with positive limiting mixed-simple mass fraction, X/sqrt(a) must escape every bounded interval (more precisely on every subsequence with a uniform positive lower mass fraction).

## 3. Pure simple mass: stronger explicit fraction, not a vanishing theorem
Use the inherited paper-level sparse-trinomial lemma in ../sparse-trinomial-mass-20261211/PROOF.md, sections 1--2, at A=B=1. For a pure arm with seed 2^ell-1, ell prime, k=ell+t, s=t+1, its conclusions are k<a^(15/16) eventually uniformly and k<=3+s+sqrt(2as) (the additive constant 3 comes from 1+2 log2(A+B)). The lemma's proof was read and its asymptotic use and subsequent sieve accounting rederived; no claim of new independent end-to-end formal verification of that prior sparse lemma. The prime 3 leaf is harmless and has bounded length by the modular return at ell. For all other pure arms t<ell and the Fermat divisor return gives t<4*2^v2(ell-1)-2. Each fixed prime r for which 2 is primitive forces r-1|ell-1 if t+1>=2(r-1).

Use 20 explicitly checked primitive-root primes (3,5,11,13,19,29,37,53,59,61,67,83,101,107,131,139,149,163,173,179). Let M be the lcm of odd parts of r-1; exact M=416011035763548225, phi(M)=132566796730368000. For dyadic bands 2^j<=t<2^(j+1), j>=9, distinct pure leaves have distinct prime ell=1 mod m_j=M*2^(j-1). Set K_j=3+4sqrt(a*2^j). All k<=K_j, and j<=(15/16)log2 a eventually. Thus ln(K_j/m_j)>=(ln a)/64 for sufficiently large a, because M is fixed. Montgomery--Vaughan, The large sieve (1973), Theorem2 eq.(1.10), p.121, DOI 10.1112/S0025579300004708 (page image checked): #eligible ell<=2K_j/(phi(m_j)ln(K_j/m_j)). Multiplying by K_j bounds log2 root mass in one band by
 512/(phi(M)*ln a) * (18/2^j+32a).
There are at most 2 ln a bands for large a. Short depths t<512 contribute o(a) by the elementary prime-count bound at ell=O(sqrt(a)) and k=O(sqrt(a)). Hence
 limsup (sum_{pure simple roots} log2 p)/a <= kappa=32768/132566796730368000 < 10^-12.
This improves the earlier 16-prime constant using a finite 20-prime set; does NOT assert Artin's conjecture or o(a) for pure roots.

As the product of all ordinary binary true roots is (2^a+1)/5^c with c=v5(2^a+1)<=1+log_5 a by LTE, its log2 is a-O(log(a+1)). Thus in any a-divergent exact E sequence with X=O(sqrt(a)),
 liminf (sum_{non-simple true binary roots} log2 p)/a >=1-kappa.
The same conclusion holds if all mixed simple weights are uniformly bounded, even without any total-X bound. In particular the all-simple binary forest class is finite at the square-root transfer scale, or with bounded individual mixed weights. Indeed a-divergence excluded; v2(E) gives sum_{p in P}v2(p+1)=a, so |P|<=a, and fixed prime-count finiteness follows from Subbarao--Warren 1966, Theorem4 p.153, DOI 10.4153/CMB-1966-018-4 (page image checked). No assumption of bounded number of simple leaves or internal unit rows.

## 4. Protected topmost nonregular vertex: unit-run polynomial extension
Call internal x nonregular if it has at least two children or its full smooth multiplier m_x=2^h5^w is not 2. For any non-simple tree, the topmost nonregular x is unique and its root p=1+2^t(x-1), t>=0. Fix L0,K0,B, where L counts leaves in THIS tree, K counts its internal multiplier-not-2 vertices as in official R2 (branching with multiplier2 not counted). Suppose L<=L0, K<=K0 and either (i) 5|m_x or (ii) an immediate ordinary child r of x is <=B. Then uniformly for all such binary true roots,
 log p=o(a).
Proof: collapse all maximal unary multiplier-2 runs via integral polynomial maps y->1+V(y-1), V=2^length. Retain leaves and nonregular rows y=m prod(children)-1. At most 2L0+K0 retained vertices and a bounded number of collapsed runs, since branching vertices <=L-1. Thus a finite family of fixed integral polynomial templates in independent positive {2,5}-units M,V. All coordinate heights O(a): actual multipliers and powers V are <=2^a+2. No division by 2^length-1 occurs. This is why no 5-charge condition on lower repeated unit runs is needed.

In (i), set auxiliary valuation prime ell=5. The upper suffix has t<=2 by the forbidden ordinary label divisible by5, so freeze t. Under arbitrary algebraic inputs preserving individual ell-adic valuations all variables are integral at ell, m_x remains in maximal ideal, x=-1 modulo that ideal, and the final root polynomial equals 1-2^(t+1)!=0 modulo ell. In (ii), pass to one of finitely many r<=B, put ell=r, freeze the selected child value r in the polynomial (its lower subtree need not be described). The earlier exact child-return bound t+1<ord_r(2) makes t belong to a finite set. Again x=-1 mod ell after valuation-preserving input changes, and p=1-2^(t+1)!=0 mod ell. In both cases ell odd and the root polynomial is nonvanishing throughout the corresponding algebraic valuation region, even though other inputs can vary arbitrarily.

Apply the valuation-protected gcd lemma of ../valuation-coset-compressed-forest-20261211/PROOF.md, section1, with source P(Z)=Z+1, beta=2, and S={2,5}. For completeness its dimension descent uses Levin--Wang Theorem1.13(a) (2020 DOI 10.1515/crelle-2019-0033, publisher HTML theorem read). On any connected exceptional coset containing infinitely many counterexample points, choose an actual rational point as origin and saturated-lattice monomial coordinates. If Z constant then a bounded. Otherwise Z=Z0Y_1^g after unimodular change, g>=1. On each fiber Z=-1 choose Y1 an ell-adic unit solving Y1^g=-1/Z0 and all other Y=1. Every ambient input retains its valuation; the root polynomial stays nonzero. Hence it and Z+1 are coprime on that coset (clear Laurent monomials, irrelevant to gcd outside S). Reapply the theorem to the fixed-height-O(a) rational S-unit parameters. Dimension strictly decreases, contradiction. Therefore log gcd outside S=o(a); since p is ordinary and divides 2^a+1 and the actual polynomial value, this proves the claim. Both e parities and sibling 8|e, no cap on local exponents or unary-run lengths. This extends earlier compressed-root result whose repeated words required 5-charged factors, by using denominator-free exact unit-run compression and protection at x instead of just at true root.

## 5. Finite classes without a global L/K upper bound
Fix L0,K0,B,C0. Suppose X<=C0 sqrt(a), and every non-simple binary tree has local L<=L0,K<=K0 and topmost x with an immediate ordinary child <=B. Distinct root trees have distinct such children by unique supply, so there are at most B such trees. Section4 yields total non-simple log mass=o(a), contradicting section3. Hence this entire class is finite, via fixed-count theorem. Replacing X<=C0 sqrt(a) by a fixed bound on all mixed simple leaf weights gives the same conclusion, without any total-transfer bound. If e bounded, X<=e, and one may allow case (i) as well for each non-simple tree: number of charged x <=e, plus <=B other trees. Thus finite even with arbitrary many potential simple trees and arbitrary depths. More generally whenever X=O(sqrt(a)) and the number of protected non-simple trees is uniformly bounded, their total root log mass is o(a). One cannot sum pointwise little-o over an unbounded number of charged trees. No claim that all actual trees satisfy local complexity or protection. In a fixed-e divergent hypothetical sequence, for every fixed L0,K0,B, at least fraction 1-kappa of binary root log mass asymptotically lies in non-simple trees outside this protected bounded-local-complexity class. This is a genuine structural obstruction, not a proof that all such divergent sequences impossible.

## 6. Verification and sources
Exact local Python standard library check.py executed twice with identical JSON; 24 genuine finite mixed-prime-path endpoints, 36 binary source exponent checks, 36 quotient/divisibility checks, 1000 synthetic protected polynomial trees with 4000 valuation-preserving twists, 20 primitive root and lcm/phi calculations. Independent connector JS used direct modular-order enumeration and separate arithmetic tests, twice identical: same 24/36/36/20 and M/phi, 37550 synthetic modular protection checks. Finite checks are not UPN witnesses and do not prove analytic theorems. No Lean/kernel/axiom/official checker run. Original H2 and its children and sibling remain open, no universal a/e/X/L/K cap and no completion percentage. Original public problem: https://www.erdosproblems.com/1052 ; formal statement https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean . This standalone handwritten report is added without overwriting the massive shared ledger. Single-file size checked against storage budget; actual Git checkout storage-guard script not run. No official fork mutation/submission or lease changes.

Compact exact replay for the key arithmetic inequalities:
```python
from math import gcd,isqrt,lcm
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def order(p):
    x=1
    for k in range(1,p):
        x=x*2%p
        if x==1:return k
    raise AssertionError
cnt=src=0
for h in range(1,17):
    w=1
    while (x:=(1<<h)*5**w-1)<=65536:
        p=x;t=0
        while p<=65536 and p!=5 and prime(p):
            assert t<=2
            k=h+t;C=(1<<(t+1))-1
            assert p==(1<<k)*5**w-C
            cnt+=1;o=order(p)
            if o%2==0:
                for z in (1,3,5):
                    a=o//2*z;u,r=divmod(a,k)
                    assert pow(2,a,p)==p-1
                    N=C**u*(1<<r)+5**(u*w)
                    assert N%p==0
                    Q=N//p
                    assert (C*Q+5**(u*w))%(1<<r)==0
                    assert r<3*u*w+4 and k*k<6*a*w+5*k
                    assert pow(5,2*a*w,p)==pow(C,2*a,p)
                    src+=1
            p=2*p-1;t+=1
        w+=1
assert (cnt,src)==(24,36)
P=(3,5,11,13,19,29,37,53,59,61,67,83,101,107,131,139,149,163,173,179)
M=lcm(*((p-1)//((p-1)&-(p-1)) for p in P))
assert all(prime(p) and order(p)==p-1 for p in P)
assert M==416011035763548225
F=M
for p in (3,5,7,11,13,23,29,37,41,43,53,89):
    F=F//p*(p-1)
assert F==132566796730368000 and 32768*10**12<F
print(cnt,src,M,F)
```
