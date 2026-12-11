# Compressed binary-root binomial-factor rigidity and rough odd-part exclusion (2026-12-11 JST)

Status M/C/O: paper proof with classical Subspace-Theorem gcd and Vahlen--Capelli inputs; exact arithmetic regression executed; original H2 and official R2 children remain unresolved in this research. Initial shared ledger blob cf8c2045cb2be85975f9c9df36b09ffc7059eaad read; relevant historical mixed-mark-moving-gcd, monic-boundary-charge, fixed-e-compressed-cone, signed-charge-cores, local-packet-complexity and pure-arm records compared. Official parent and R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread. Individual assigned/child Left to Solve pages attempted but inaccessible. Public #1052 open. Targeted continuity, not archive-wide reproof, full official tree/lease audit or worldwide novelty claim.

Credit ../binary-arm-mass-critical-transfer-20261211/PROOF.md (5b10766) for previous protected terminal trees and mass corollaries; ../valuation-coset-compressed-forest-20261211/PROOF.md for exceptional-coset descent; ../mixed-mark-moving-gcd-20261205/PROOF.md for source-aligned degree comparison for uncompressed marked rows; ../source-character-rank-20261211/PROOF.md for compressed template setup; ../fixed-e-compressed-cone-20261208/PROOF.md for denominator-free unit-run compression and the Fermat-seed obstruction; ../signed-charge-cores-20261204/PROOF.md for earlier signed-half exclusions under odd-e premises; ../simple-arm-residue-high-dyadic-20261211/PROOF.md for finite modular return in pure arms. The new contribution is the prime-value/leading-coefficient argument for arbitrary compressed trees, removal of all topmost protection assumptions, exponential lower bound on every label of a macroscopic bounded-local-complexity tree, and the rough odd-part consequence in both parities. No uniform complexity or exponent upper bound assumed proved.

## 1. Main theorem

Let E be exact single-five balance (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p, a,e>0, P distinct ordinary odd primes outside {2,5}. Every ordinary prime has one supplier, so all complete trees are disjoint and child labels strictly decrease. In a true binary-root tree T_p, root p divides 2^a+1. Let L count leaves and K count internal rows whose full smooth multiplier differs from 2, exactly as in official R2. Thus a branching multiplier-2 row is not included in K.

For fixed L0,K0 and delta>0, there exist constants A,Q (ineffective) such that for a>A, every such T_p with L<=L0,K<=K0, log2 p>=delta*a satisfies all of:
(i) every row has zero five-charge;
(ii) there is an integer 1<=q<=Q and a primitive irreducible U(Z) in Z[Z] dividing 1+2^a Z^q, with positive leading coefficient, U(1)=p, LC(U)=2^H, H=sum_T v2(v+1);
(iii) every label v in the tree obeys v>=2^(a/q)/(4q) (for sufficiently large a).

In particular, uniformly over bounded-local-complexity trees that have a positive five-charge ANYWHERE, log p=o(a), with no condition on X or e. The same holds for trees that contain a label bounded by a fixed B, and more generally for trees with minimum log2 label=o(a). No assumption of bounded unit-run lengths. This holds more generally for a fixed finite odd hub alphabet: assume each ordinary vertex is a genuine odd prime outside the hubs, with multiplier 2^h times a positive integral S-unit supported on those odd hubs. Then (i) holds with all odd hub charges zero; the proof uses the fixed alphabet only in the S-unit theorem, and the entire prime-label tree and unique-supply hypotheses must still hold. No extension to moving hub sets or composite/prime-power ordinary labels is claimed.

## 2. Compression and exceptional-coset selection

Mark all leaves, all branches and all unary rows with multiplier !=2. There are <=2L+K marks, by elementary finite-forest branch counting. Compress every maximal unit run above mark i, of length t_i>=0, as
 P_i=1+V_i(M_i prod_child P_j-2),
 M_i=2^{h_i}5^{w_i}, V_i=2^{t_i}.
Freeze empty runs as V_i=1 (not a coordinate). At each original point the bottom mark prime is M_i prod_child P_j-1; the top P_i is the last actual prime of that run. The compressed root P is an integer polynomial of the individual independent coordinates U_i=2^{h_i}, W_i=5^{w_i}, and nonempty V_i=2^{t_i}; using a different W_i for every mark is allowed. Both dimensions and shapes range over a fixed finite set. All coordinate log heights O(a) since exact cancellation 2^H5^W=p F(T_p), 1<F(T_p)<2, H=sum_i(h_i+t_i), W=sum_i w_i. In particular H<=a+O(1).

Consider any countersequence a->infinity with the fixed local bounds and log2 p>=delta*a. Pass to one compressed shape. Add source coordinate z=2^a, and let the points lie in the rational S-unit torus with S={2,5,infinity}. We will find a connected torus translate T containing infinitely many points on which some common irreducible Laurent factor D of P and z+1 has v_p(D(actual point))>=1 for infinitely many of them.

Start with full torus. At a connected translate with infinitely many points, choose an actual rational S-unit point as origin and saturated-lattice monomial coordinates. The new parameters are rational S-units of log heights O(a), by integral monomial inverse maps. If z is constant, a bounded, impossible. Factor the restricted P in the rational Laurent ring and remove ALL powers of factors associated to factors of z+1. Enlarge S by finitely many coefficient primes for these fixed factorizations; all factor evaluations are integral outside S. Since P(actual)=p tends to infinity, p is outside enlarged S eventually and divides one of those factors. If it divides a common factor along an infinite subsequence, we are done. Otherwise p divides the remaining coprime factor R0 infinitely often. A constant or Laurent monomial R0 cannot be divisible by p for large p. Apply Levin--Wang, J. reine angew. Math. 767 (2020),77--107, Theorem 1.13(a), DOI 10.1515/crelle-2019-0033, to R0,z+1 in torus parameters. Laurent monomials may be cleared, ignoring powers of parameter units; the resulting polynomials after removal of monomial factors are coprime. As p divides both evaluations and log p>=delta*a ln2, choose epsilon small relative to their O(a) coordinate heights. The points lie in finitely many translates of proper subgroups. Select one connected component containing infinitely many; its image has strictly smaller dimension in T. Iterate. Dimension zero contradicts a->infinity. Thus the desired T and common factor exist. The theorem is used only on COPRIME restrictions; source-involving exceptional cosets are not discarded. The published HTML theorem was reread.

## 3. Specialization along a nonnegative integer direction

On this fixed T, pass to limits alpha_i=lim h_i/a, lambda_i=lim t_i/a. They exist after subsequence since total H<=a+O(1). Ambient vector alpha=(1,(alpha_i),(lambda_i),(0 for the five variables)) lies in the rational tangent kernel of all character equations defining T: take 2-adic valuations in those equations and divide by a. Intersect that rational linear space with coordinate hyperplanes for the five variables and any zero limit coordinates. By simultaneous Dirichlet approximation in an integral basis of its lattice, find an integer vector (q,j_i,k_i,0) arbitrarily close to a positive integer multiple of alpha, with q>0, j_i,k_i>=0, frozen zero coordinates respected, and sum_i(|j_i-q alpha_i|+|k_i-q lambda_i|)<1/4. This follows by approximating the finitely many coordinates of alpha in a lattice basis modulo integers; large multiples exist (if rational, exact multiples). Fix the vector; for sufficiently late actual points,
 J=sum_i(j_i+k_i) <= qH/a+1/2.
Along the monomial curve obtained from an actual point by z->2^a Z^q, U_i->2^{h_i} Z^{j_i}, V_i->2^{t_i} Z^{k_i}, W_i unchanged, all character equations remain valid. Empty runs have k_i=0. The tree polynomial becomes R(Z) in Z[Z], R(1)=p, and source becomes 1+2^a Z^q.

Specialize the common factor D and its complementary factors. They do not vanish identically, since at Z=1 the source and tree are both nonzero. Laurent monomial shifts clear negative exponents. For each actual p outside fixed coefficient primes, specialized Laurent coefficients are p-integral (actual parameters S-units). In the source factorization the minimum Laurent exponents add to zero, and its constant term is 1. Thus each normalized polynomial factor has p-adic content zero; equivalently its rational scalar times primitive integral factors is a p-unit by Gauss over Z_p. Because p divides D(1), some primitive irreducible integral factor U of 1+2^a Z^q divides R over Q and satisfies p|U(1). By Gauss over Z, U divides R in Z[Z]. R(1)=p is prime, so |U(1)|=p. Normalize LC(U)>0. Its degree d>=1, constant term has absolute value 1, and every root has modulus rho=2^(-a/q). Therefore LC(U)=2^(ad/q), and U(1)>0 for large a (the real roots are small and conjugate pairs give positive factors). Hence p=U(1)<=2^(ad/q)(1+rho)^d.

The recursive specialization preserves degree exactly J: core M_i Z^{j_i} prod child polynomials has positive leading coefficient; if it has degree zero its value at 1 is bottom prime+1>=4 and subtracting 2 leaves a positive integer. If core degree positive, subtracting 2 does not affect its leading coefficient. The final run multiplication and addition of 1 similarly give degree j_i+k_i+sum child degrees and positive leading coefficient, including constant cases. Thus degree R=J. From H<=log2 p+1,
 J<=d+(q/a)(d log2(1+rho)+1)+1/2<d+1
for sufficiently large a with fixed q. U|R gives degree R>=d; equality holds. Evaluating at 1 gives R=U, not merely proportional or divisibility.

## 4. Leading coefficient obstruction and exponential lower labels

The leading coefficient of R is a pure power of 2. At any positive-degree compressed subtree:
- If its core degree (j_i+sum child degrees) is positive, LC is V_i*M_i times the product of child leading coefficients. A child of degree zero contributes its positive odd prime actual value, so cannot occur in a pure-power-of-two leading coefficient. Any positive odd charge in M_i is likewise impossible.
- If its core degree is zero, its run slope is positive (and its actual run is nonempty). LC=V_i*(bottom prime-1). For pure power-of-two LC the bottom prime is 2^m+1. If prime, m is a power of two by factorization of plus powers, or m=1. For m=1 the next actual unit step is 5, excluded; for m even the next step 2^(m+1)+1 is a multiple of 3 greater than3. Thus this case is impossible. In the fixed odd-hub generalization, if 5 is not a hub then the first step could be 5; that case has bottom 3 and next 5, and a later step 9 composite. Therefore the full conclusion for an arbitrary fixed alphabet requires additionally that 5 is excluded as an ordinary prime, or that the bottom-3-to-5 length-one run is frozen as a fixed constant (degree zero). To implement the latter, collapse that fixed actual pair to constant 5 in the template, with its row charges fixed. Any positive-degree ancestor would then have that odd constant in its leading coefficient, or a forbidden run-only degeneration. A bounded root tree itself cannot be macroscopic. This handles the fixed-alphabet claim by freezing the only exceptional pair.

Induct down from the positive-degree root: every core and child degree is positive, every odd charge zero, and LC(R)=prod_i V_i M_i=2^H. Consequently H=ad/q, W=0. This uses actual prime labels and not any primality of deformed values. In the single-five case no exceptional freezing is needed.

For any actual label v,
 ln(1+1/v)<=ln F(T_p)=ln(LC(U)/U(1))<=-d ln(1-rho)<=2d rho.
Since ln(1+1/v)>=1/(2v), obtain v>=2^(a/q)/(4d)>=2^(a/q)/(4q).

The argument applies to EVERY hypothetical a-divergent sequence with the fixed bounds and macro p condition; it yields a subsequence with fixed q and these exact conclusions for all sufficiently late points. Uniform Q,A now follow by contradiction: if no bounded Q and cutoff A existed for the joint conclusions (i),(ii),(iii), take counterexamples with a>n failing all choices q<=n (including failures of (i)). The extracted subsequence with fixed q contradicts this. Enlarge A so rho<=1/2 for q<=Q. In particular a uniform exponential exponent epsilon=1/(2Q) works eventually. This establishes section 1 and its two pointwise little-o corollaries without a rate claim.

## 5. Rough odd-part consequence (all parities)

For fixed L0,K0,delta, take Q from section 1. If a has no odd prime factor <=Q (including pure dyadic a), any macro p as above would have gcd(a,q) a power of two. Vahlen--Capelli over Q states that T^q-c is reducible iff c is a rational rth power for some prime r|q, or 4|q and c=-4 times a rational fourth power. Checked Koley--Reddy, Irreducibility of x^n-a, Mathematics Student 89 (2020),169--174, Theorem1 p169, text and page image at https://indianmathsoc.org/ms/mathstudent-part-1-2020.pdf#page=176. Apply to reciprocal T^q+2^a, c=-2^a. No odd common prime and no square possible. Except when 4|q and a=2 mod4 it is irreducible (q=1 trivial). Thus U=1+2^a Z^q and p=1+2^a>LC(U), incompatible with pure tree pF=LC(U), F>1.

In the exceptional case write a=2s, s=2m+1 odd; q multiple 4. gcd(a,q)=2. Since LC of every irreducible factor has exponent ad/q integral, each factor degree multiple of q/2. The explicit Sophie Germain factors
 1 +/- 2^((a+2)/4) Z^(q/4) + 2^(a/2) Z^(q/2)
are therefore both irreducible (degrees q/2). Positive half at1 exceeds its LC=2^s and is impossible. Negative half would give pure tree root p=2^s-2^(m+1)+1 and H=s. It is impossible for m>=19, as follows (rederive the earlier signed-half unary arithmetic without odd-e premises).

F=2^s/p=1/(1-2^-m+2^(-2m-1)). Every leaf is Mersenne prime 2^h-1. A leaf with h<=m already contributes too much, so h>=m+1. Two leaves would cost >s, hence the whole tree is a single unary path. Its path abundance <=(leaf+1)/(leaf-1) by telescoping, so h>=m+2 would give too little abundance. Thus h=m+1. The remaining unary height sum is m. Expanding successive p_i=2^b_i p_(i-1)-1 gives
 p=2^s-2^m-sum_i 2^(sum of subsequent b_j).
The last sum must equal 2^m-1 and its exponents are distinct in [0,m-1], so uniqueness of binary expansion forces all b_i=1 and path length m. Thus labels are 1+2^(i+1)(2^m-1), 0<=i<=m. Since 2 is primitive modulo11, m>=19 forces 10|m; otherwise among the first20 labels two are multiples of11. Put k=v2(m); then m>=5*2^k. Fermat divisor 2^(2^k)+1 divides both labels at i=2^(k+1)-2 and i=2^(k+2)-2, both <=m, contradicting distinct prime labels. No primality conjecture or numerical extrapolation. This signed-half argument overlaps earlier odd-e proofs; the both-parity application is what matters here.

Therefore for every fixed local complexity and positive mass fraction, the existence of a large-a macroscopic ordinary binary true root forces some odd prime <=Q to divide a. In particular on ANY a-divergent sequence whose least odd prime factor tends to infinity (least odd prime factor of a power of two defined as infinity), every bounded-local-complexity root has log p=o(a), uniformly, even with unbounded odd charge and X. This does not rule out roots with increasing complexity, nor the aggregate of unboundedly many individually sublinear roots.

## 6. Consequences, using preceding arm mass theorem as a paper-level input

Use ../binary-arm-mass-critical-transfer-20261211/PROOF.md sections2--3: along X=O(sqrt(a)), mixed simple total mass=o(a), pure simple limsup mass/a<=kappa<10^-12 (depends on inherited sparse-trinomial lemma and sieve estimate, not independently reproved here). Thus non-simple true binary roots carry >=1-kappa asymptotic fraction. The same conclusion if every mixed simple weight is uniformly bounded.

For fixed X0,L0,K0,B, the entire class with X<=X0 and every non-simple binary root tree having local L<=L0,K<=K0 and EITHER positive five-charge ANYWHERE or ANY ordinary vertex <=B is finite: at most X0+B such trees by disjoint supply, each log p=o(a), contradiction. This removes topmost protection assumptions in previous finite class; it permits arbitrarily many other simple trees, and no bound on e is assumed (fixed e is a special case). For X=O(sqrt(a)), analogous finite class when every non-simple tree contains an actual bounded vertex <=B, with no restriction on its position and no bound on global number of simple trees. In rough odd-part sequences with bounded number of nonsimple binary roots and bounded local L,K for them, under X=O(sqrt(a)), their individual o(a) bounds contradict the same mass estimate. Thus that divergent regime excluded; small odd factors or unbounded number/local complexity remain. No general absolute a/e bound.

Finite a implies finite UPN class by v2(E): |P|<=sum_P v2(p+1)=a, and Subbarao--Warren, Unitary Perfect Numbers (1966) Theorem4 p153, DOI 10.4153/CMB-1966-018-4 (page image checked). These finite-class corollaries are distinct from asserting a universal L,K upper bound or equivalence to H2. Original problem and both parity branches remain open.

## 7. Verification

Actually executed local Python3/SymPy1.14.0 arithmetic replay twice, identical stdout (cmp success). 275 complete local genuine distinct-prime trees from roots <6000, 2200 exact integer-polynomial specializations, 290 independent symbolic comparisons, 403 positive-degree pure-leading-coefficient controls, 893 primitive binomial irreducible factor checks, 602 rough-odd-part factor checks, 4095 signed-half composition controls and 982 modular controls. Local tree fixtures satisfy intrinsic prime/unique-child closure, not claimed to be full UPN solutions. Exact check.py SHA256 032e00d0e1c376a1862bc89bab4e291e8817894008fd1161e3fef38da2e58b9d; log SHA256 856b66419f9310639806fe30b69f93223f627e06a0e22f28d150d7de6cbc7d79. These arithmetic checks do not verify the analytic theorem or replace the paper proof. Lean/Lake commands absent; no kernel, axiom or official checker verification, no official submission. Individual target pages inaccessible; official definitions read. New independent small report avoids concurrent overwrite of large shared ledger; no active Lean imports or generated archives. Single new text blob is within storage budgets; actual checkout storage-guard script not run. No measured progress percentage.

Sources: https://doi.org/10.1515/crelle-2019-0033 (Theorem1.13(a), publisher HTML); https://indianmathsoc.org/ms/mathstudent-part-1-2020.pdf#page=176 (Capelli Theorem1); https://doi.org/10.4153/CMB-1966-018-4 (Theorem4); https://www.erdosproblems.com/1052 ; https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean .


Exact replay (Python, SymPy 1.14):
```python
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import gcd, prod
from random import Random
import json
import sympy as s

x=s.Symbol('x')

@dataclass(frozen=True)
class Node:
    h:int
    w:int
    t:int
    bottom:int
    root:int
    children:tuple

@lru_cache(None)
def closure(p):
    if p in (2,5) or not s.isprime(p):return None
    f=s.factorint(p+1)
    ch=tuple(int(q) for q,j in f.items() if q not in (2,5))
    if any(f[q]!=1 for q in ch):return None
    labels={p}
    for q in ch:
        c=closure(q)
        if c is None or labels.intersection(c):return None
        labels.update(c)
    return frozenset(labels)

@lru_cache(None)
def compress(p):
    root=p;t=0
    while True:
        f=s.factorint(p+1);ch=tuple(int(q) for q in f if q not in (2,5))
        h=int(f.get(2,0));w=int(f.get(5,0))
        if len(ch)==1 and h==1 and w==0:
            p=ch[0];t+=1
        else:break
    assert root==1+(1<<t)*(p-1)
    assert (1<<h)*5**w*prod(ch)==p+1
    return Node(h,w,t,p,root,tuple(compress(q) for q in ch))

def flat(n):return [n]+[z for c in n.children for z in flat(c)]
def multiply(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return c

def model(n,slopes,records):
    j,k=slopes[n.root];A=[1]
    for c in n.children:A=multiply(A,model(c,slopes,records))
    M=(1<<n.h)*5**n.w;V=1<<n.t
    A=[0]*j+[M*z for z in A];coredeg=len(A)-1
    A[0]-=2
    A=[0]*k+[V*z for z in A];A[0]+=1
    while len(A)>1 and A[-1]==0:A.pop()
    assert sum(A)==n.root
    assert A[-1]>0
    assert len(A)-1==j+k+sum(records[c.root][0] for c in n.children)
    records[n.root]=(len(A)-1,coredeg,A[-1])
    if len(A)>1 and A[-1]&(A[-1]-1)==0:
        # The leading-factor obstruction in the proof.
        assert coredeg>0 and n.w==0
        assert all(records[c.root][0]>0 for c in n.children)
    return A

rng=Random(1052);cnt=Counter()
for p in list(s.primerange(3,6000)):
    p=int(p);cl=closure(p)
    if cl is None:continue
    t=compress(p);nn=flat(t);cnt['genuine_local_trees']+=1
    assert prod((1<<z.h)*5**z.w*(1<<z.t) for z in nn)*prod(cl)==p*prod(v+1 for v in cl)
    for _ in range(8):
        ss={n.root:(rng.randrange(4),rng.randrange(4) if n.t else 0) for n in nn};rec={}
        co=model(t,ss,rec);cnt['integer_polynomial_controls']+=1
        assert len(co)-1==sum(sum(v) for v in ss.values())
        if len(co)>1 and co[-1]&(co[-1]-1)==0:
            cnt['positive_degree_pure_leading_controls']+=1
            assert all(rec[n.root][1]>0 and n.w==0 for n in nn)
            assert co[-1]==1<<sum(n.h+n.t for n in nn)
        if rng.randrange(7)==0:
            def independent(n):
                j,k=ss[n.root];M=(1<<n.h)*5**n.w;V=1<<n.t
                return 1+V*x**k*(M*x**j*prod(independent(c) for c in n.children)-2)
            assert s.Poly(independent(t),x).all_coeffs()==list(reversed(co))
            cnt['independent_symbolic_controls']+=1

for a in range(1,41):
    for q in range(1,19):
        f=s.Poly(1+(1<<a)*x**q,x);unit,factors=s.factor_list(f)
        assert unit==1 and all(j==1 for _,j in factors)
        for g,_ in factors:
            d=int(g.degree());c=int(g.LC());C=int(g.TC());assert abs(C)==1 and c>0 and c**q==1<<(a*d)
            cnt['binomial_irreducible_factors']+=1
        oddg=gcd(a,q)
        while oddg%2==0:oddg//=2
        if oddg==1:
            split=a%4==2 and q%4==0
            assert len(factors)==(2 if split else 1)
            if split:
                assert sorted(int(g.eval(1)) for g,_ in factors)==[(1<<(a//2))-(1<<((a+2)//4))+1,(1<<(a//2))+(1<<((a+2)//4))+1]
            cnt['rough_odd_part_factor_checks']+=1

# Independently verify the negative signed half calculation and the obstruction
# for every possible unary word of small total height (no prime assumption here).
def compositions(m):
    if m==0:yield ();return
    for k in range(1,m+1):
        for r in compositions(m-k):yield (k,)+r
for m in range(1,13):
    target=(1<<(2*m+1))-(1<<(m+1))+1
    sols=[]
    for word in compositions(m):
        p=(1<<(m+1))-1
        for h in word:p=(1<<h)*p-1
        if p==target:sols.append(word)
        cnt['signed_half_composition_controls']+=1
    assert sols==[(1,)*m]
for m in range(19,1001):
    labels=[(1+pow(2,i+1,11)*(pow(2,m,11)-1))%11 for i in range(20)]
    if m%10:assert labels.count(0)==2
    else:
        k=(m&-m).bit_length()-1;F=(1<<(1<<k))+1
        i,j=(1<<(k+1))-2,(1<<(k+2))-2
        assert i<j<=m
        assert all((1+pow(2,l+1,F)*(pow(2,m,F)-1))%F==0 for l in (i,j))
    cnt['signed_half_modular_controls']+=1
print(json.dumps(cnt,sort_keys=True))
```
