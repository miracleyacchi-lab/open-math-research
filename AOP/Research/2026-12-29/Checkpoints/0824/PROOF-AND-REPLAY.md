# Prime-box arithmetic existence theorem for all nonobstructed conservative physical-star profiles
2027-01-01; independent audit requested. This bypasses the rational affine-root method entirely. It proves an unbounded, quantitatively numerous set of actual integer formats to which the previously audited geometric construction applies; it does NOT prove every tensor format, every exact integer room profile, or any new Lean theorem.

## 1. Statement and precise scope
Let P be the 28 pairs (m,δ) in the exact conservative strict slope-gate region:
m=4,5 with δ=1..4; m=6,7 with δ=1,2; m=8..23 with δ=1.
Write n=δ+1. For R∈{−1,0,1}, seek exact arithmetic profiles
    d=m p+1, c=m r+1, g0=δ p−r−R,
    a+b=m g0+δ+2, D=n d−mR=a+b+c+d−3,
    N=abcd, s=(N−R)/D, h=(s−(m−1)p−1)/d.
Require positive integers a,b,c,d≥2,p,r,h≥1,g0≥2 and the actual general physical star gates. For R±1 any prime ℓ dividing gcd(m,n) for which X²−X+R has no root modulo ℓ obstructs ALL such integer arithmetic profiles. Conversely for the other profiles in P, the theorem below proves infinitely many integer examples satisfying all geometric gates, with each such format nondefective at every ordinary secant rank. There are exactly 24 obstructed, 60 nonobstructed triples (including all 28 R=0 profiles). For each nonobstructed triple the existence holds in arbitrarily small fixed open boxes of feasible slope space, for every sufficiently large prime in an explicit associated residue class. Indeed there are Ω(q) different formats per such prime q, with constant depending on the box and (m,δ,R). The corresponding dimensions all tend to infinity with q. No assertion that every individual integer format in these profiles is solved if outside the physical gate.

One can additionally choose boxes making every first pure same-sign split impossible for 22 of the 60 profiles: all 16 nonobstructed R−1 profiles, and all six nonobstructed R+1 profiles with δ≥2. R0 is not given a same-sign obstruction. This result strengthens the preceding 30 explicit affine-line seeds; those remain separately preserved as explicit rational progressions and need not be recomputed.

## 2. Exact modular reduction and prime choice
For R=±1 let A=mn, B=n−mR and G=gcd(A,B)>0 (take gcd with |B|, also when B=0). D=A p+B. Since c,d≡1 and a+b≡1 mod any ℓ|gcd(m,n), exact room congruence N≡R modD implies a is a root of a²−a+R modℓ. Count and proof of excluded cases: m even and δ odd: ℓ=2 excludes either R (22 triples); additionally (m,δ,R)=(6,2,−1), ℓ=3; and (5,4,+1), ℓ=5. No other obstruction among P. Direct gcd check (included exact code) shows that in every nonobstructed nonzero-R profile G=1 except (6,2,+1), G=3 and (5,4,−1), G=5. In these two cases both m,n divisible by G, and the exact roots mod G are a=2 mod3 and a=3 mod5 respectively. Hence prescribing that a residue solves full congruence modulo G because c=d=1, a+b=1 modG for ALL p,r.

For each nonobstructed nonzero-R triple choose primes
    q ≡ B/G (mod A/G).
The modulus and residue are coprime by gcd definition. Dirichlet's theorem gives infinitely many positive primes; ignore the finite primes dividing Gmn and those ≤3. Define p=(Gq−B)/A, a positive integer for all sufficiently large such q; then D=Gq and p=(G/A)q+O(1). Mod q the exact sum relation a+b+c+d=D+3 implies
    a+b+c = 3−mR/n = S (mod q)
because d=mR/n mod q is nonzero. Also N≡R modq iff abc=n/m=T (mod q). Thus choose a,c as a solution of the fixed plane curve
    F(a,c)=a c(S−a−c)−T=0 (mod q).
Pick c≡1 modm and (when G>1) a in the root residue modG. Set r=(c−1)/m, b=m(δ p−r−R)+δ+2−a (not an arbitrary residue; integer determined). Then automatically abc=T modq because b reduces to S−a−c, and CRT gives all N≡R modD. s=(N−R)/D integer. As proved in arithmetic generator, gcd(d,L)=1 since dH−Ls=R, d g=pL−R, g=pδ−R. Hence h=(s−(m−1)p−1)/d is also integer: dH≡R modL and d(−g)≡R modL give H+g≡0 modL; h=(H+g)/L−1 yields s=d h+(m−1)p+1. All count identities follow. No hidden modular condition.

For R=0 use primes q≡1 modm (Dirichlet), q>max(3,m,n), p=(q−1)/m, d=q. Then D=nq. The EXACT combined room and h congruence from generator is
    abc ≡ n((m−1)p+1) (mod n q).
Choose a≡0 mod n, c≡1 mod m; this fulfills the mod n part. Mod q, RHS reduces to n/m because m p=−1, hence (m−1)p+1=1/m. Sum relation a+b+c=D+3−d reduces to 3, so use same curve F with S=3,T=n/m. CRT modulo n,q now proves the combined congruence, so s=abc/n is integer and s≡(m−1)p+1 mod d, making h integral. In particular no rational root condition is used at all.

## 3. Finite-field curve has uniform positive-density box solutions
We state and prove the exact distribution fact used here. Fix rational constants S,T with T≠0 and large primes q not dividing their denominators or numerator of T, q≠2,3. Let C_aff: X Y(S−X−Y)=T over F_q. For subsets I,J obtained by reducing integer arithmetic progressions of lengths ≤q and steps coprime to q, we have uniformly
    # {(x,y)∈I×J : F(x,y)=0}
    = |I||J|/q + O(√q log²q),
with absolute constants for this degree. In particular if |I|,|J|≥ε q, the count is ≥(ε²/2) q for all sufficiently large q. Proof follows.

(i) Absolute irreducibility of F. As quadratic in Y over algebraic closure k(X), discriminant
    X²(S−X)²−4XT = X[X(S−X)²−4T]
has valuation 1 at X=0 since T nonzero; hence nonsquare and the quadratic irreducible in char≠2. Coefficients (−X, X(S−X), −T) have gcd 1 in k[X], so Gauss lemma gives absolute irreducibility. Homogenization introduces no Z factor; projective curve is integral plane cubic, normalization smooth geometrically irreducible projective of genus ≤1. Its three distinct infinity points are [1:0:0], [0:1:0], [1:−1:0]. Each smooth with Z vanishing to order exactly 1: in chart X=1, equation Y(SZ−1−Y)−TZ³=0 has derivative in Y equal −1 at [1:0:0], +1 at [1:−1:0], so Z is local parameter; exchange X,Y for remaining point. Thus X/Z and Y/Z have poles at most simple. Affine points satisfy xy≠0, and singularity equations yield 2x+y=x+2y=S, so x=y=S/3 (at most one). Normalization changes the affine F_q-point count by bounded O(1) (at most the branches of one degree-three plane singularity), with no extra poles away from infinity for regular coordinate functions. For example one can bound branches by intersection with a general line through the singularity, at most3. Hasse–Weil on normalization plus finite corrections yields #C_aff(F_q)=q+O(√q); this includes singular cubic cases, no elliptic nonsingularity assumption.

(ii) Nontrivial complete linear sums. For ξ,η∈F_q not both zero, f=(ξX+ηY)/Z on normalization has at least one simple pole: at [1:0:0] if ξ≠0, otherwise at [0:1:0] since η≠0. All poles at infinity have order at most1, so total pole degree ≤3 and number of poles ≤3. Such f is not u^q−u over the algebraic closure's function field, because any pole of an Artin–Schreier difference has order a positive multiple of q whereas f has order1. By Bombieri's general additive curve sum estimate (precise statement and reference below) the sum over normalization rational points excluding poles has modulus ≤(2g−2+t+deg pole divisor)√q ≤6√q, since g≤1, t≤3, degree≤3. Removing regular points at infinity and correcting singular lift changes only O(1). Thus
    |Σ_{(x,y)∈C_aff(F_q)} exp(2πi(ξx+ηy)/q)| = O(√q)
uniformly for every nonzero pair. The result includes f whose pole at [1:−1:0] cancels.

(iii) Fourier completion. Let e_q(u)=exp(2πi u/q), `hat1_I(ξ)=Σ_{x∈I}e_q(−ξx)`. For AP step v unit modq and length H≤q, geometric series bound gives for ξ≠0
    |hat1_I(ξ)|≤min(H,1/|sin(π(vξ modq)/q)|).
Sum over ξ: because multiplication by v permutes residues, sin lower bound on distance to integer yields Σ_ξ |hat1_I(ξ)|=O(q log q). Ditto J. Fourier inversion:
    count = q^(−2) Σ_{ξ,η} hat1_I(ξ)hat1_J(η) Σ_C e_q(ξx+ηy).
Zero pair gives |I||J|/q+O(√q), since #C=q+O(√q) and |I||J|≤q². Other pairs total O(q^(−2)√q(q logq)²)=O(√q log²q). This proves the fact using only established Weil/Bombieri and elementary Fourier inversion. Integer APs need not lie wholly in [0,q−1]; each yields distinct residues since step unit and length≤q, and Fourier estimate unchanged by wraparound.

## 4. From arbitrary strict slope box to actual integer geometric gates
Select any rational strict geometric slope triple x,y,z with x+y=m(δ−z), 0<z<δ and w=max(z,δ−z)<min(x,y) satisfying all strict margins of earlier classification. Take small fixed ε>0, so all scaled (a/p,c/(mp)) in the closed rectangle centered (x,z) with side lengths 2ε imply nearby y=b/p and z'=r/p also in a region where required margins and all positive slopes are bounded below uniformly by a positive constant, for large p. This exists by continuity of the finitely many min/max rational functions and exact relation b/p=m(δ−r/p)−a/p+(δ+2−mR)/p. E.g. choose first a compact closed neighborhood of the feasible point in the plane and then choose ε small enough for perturbations O(1/p). No dependence on particular primes or labels.

For any chosen prime from §2 define integer I_p=[(x−ε)p,(x+ε)p] ∩ required a residue (mod G, or n in R=0, or all integers if G=1). Define J_p=[m(z−ε)p,m(z+ε)p] ∩ (1 mod m). Their lengths (numbers of integer terms) are respectively 2ε p/v_a+O(1), 2mε p/m+O(1)=2ε p+O(1), where v_a∈{1,G,n} fixed. Since p/q has a fixed positive limit, choose ε small enough these lengths ≤q, and each ≥ε' q for some ε'>0 and all large q. Steps v_a,m coprime q. Applying §3 to their reductions gives Ω(q) independently valid integer pairs (a,c) in these windows, each unique lift from the chosen AP. Recover b,r and all congruence identities by §2. Positive a,b,c,d and g0,r grow linearly; these are actual formats with exact signed room. Each prime produces Ω(q) formats, hence infinitely many with unbounded dimensions.

We now justify that prior strict asymptotic proof was not restricted to *affine* inputs. Denote actual ratios x'=a/p,y'=b/p,z'=r/p, w'=max(z',δ−z'). Uniformity on compact margins implies (all O constants uniform):
    ρ=max(r,g0,4)=w'p+O(1);
    n_A=(x'−w')p+O(1), n_B=(y'−w')p+O(1);
    η'=x'y'/n, Θ'=z'η', h=Θ'p²+O(p),
    h_b=η'p+O(1) for h divided as evenly as possible among r blocks.
The h formula follows directly from h=(s−(m−1)p−1)/d, s=(dabc−R)/(nd−mR), c/d=z'+O(1/p). No affine polynomial interpolation used. Since r≥const p, division error uniform. Then verify all earlier integer gates as follows.
- ρ≥max(r,g0,4) by definition; n_A,n_B≥m+1 eventually. h_b positive. Both own-match lower/upper bounds differ by at least a fixed positive multiple of p due strict first margins; floor/ceil and omitted −1,−2 terms are O(1), so choose integer x_b,y_b in intervals. This gives h_b−1≤b−1 (distinct matched columns), thus n_last=m(b−1)−(h_b−1)≥0.
- Tile capacities leading C_A/p²=min(Θ'/2,w'(x'−w')/2), C_B similarly, because outside typed totals h/2+O(p), floor pair counts O(p) correction, match losses O(p), and own forbidden subtraction O(p). Shared 2T_S/p²=(x'−w')(y'−w')/2+O(1/p). Remaining z_aux=h−h_b−C_A−C_B≥0 exactly (C_A,C_B bounded by disjoint type populations); leading Z=Θ'−min terms, with Z<((x'−w')(y'−w'))/2 by uniform positive margin. Thus z_aux≤2T_S eventually. Shared simple residual 4(m−2)T_S−m z_aux has leading (m−2)(x'−w')(y'−w')−m Z uniformly positive for m≥4 and strict margin; m h_b=O(p), so the true shared residual gate holds. 
- H0=h+q0=Θ'p²+O(p)> all forced stars/support O(p). Auxiliary strict margin implies Θ'<(x'y'−w'^2)/2: sum exclusive bounds and shared cap ≤(x'y'−w'^2)/2. Consequently H0≤ab−ρ²−m eventually and s0=ab−H0≥m. C0 exclusive X/p²=max(0,Θ'−(x'−w')(y'−w'))+O(1/p); U,V each Θ'p²/2+O(p). Strict C0 margin gives U≥X+bmax and V≥X+(2ρ−1)+2bmax (added terms O(p)). 
- s_b=mab−m h−(a+b−3)h_b−(m−1) has leading m x'y'−m z'η'−(x'+y')η'=mη'+O(1/p) because x'+y'=m(δ−z')+O(1/p). Hence s_b/(p²) uniformly positive whereas all ordinary/special neutral requirements ((m+1)h_b,n_last,(m−1)(ρ−1)) are O(p), proving exact neutral inequalities and all counts. 
Thus precisely the previously audited physical integer gates, without changing their geometry, all hold for every sufficiently large feasible-window format. Apply general physical Hom star theorem to get rank min(sD,N). For R+1 this is lower critical, add one pure point outside hyperplane for upper. For R−1 this is upper critical with unique relation, delete one tangent block having a nonzero relation component for lower. Perfect R0 as before. Monotonic subset/superset and Terracini prove every ordinary rank. Finite-field arithmetic used ONLY to generate integer dimensions with exact congruence. All actual physical tensor proof remains char0; no claim finite-field rank witnesses here.

## 5. Complete exact 28-pair slope witnesses and first-split obstruction count
For every pair in P one may set x=y=m(δ−z)/2, using the following rational z and positive margin. In every case z<n/2 and x<nm/2 STRICT (verified by Fractions below), permitting a box retaining these inequalities. For R−1, d=(D+mR)/n=(D−m)/n≤D/2 also for n=2; for R+1 and n≥3 the same is eventually true since its leading ratio d/D=1/n<1/2. Thus all four widths ≤D/2 for every sufficiently large format of these boxes. The earlier exact pure-split modular argument for R±1 then blocks every axis. There are 16 R−1 and 6 R+1 with n≥3 nonobstructed triples. For R+1,n=2, d=(D+m)/2>D/2, so no such all-axis claim. All-split-blocked statements are arithmetic, not conclusions of defectivity.

### Exact small checker source
```python
from fractions import Fraction as F
from math import gcd
P=[(m,j) for m in range(4,24) for j in range(1,m+1)
   if (m in (4,5) and j<=4) or (m in(6,7) and j<=2) or (8<=m<=23 and j==1)]
Z=["1/2","1","4/3","5/3","1/2","1","3/2","39/19","1/2","7/6","1/2","6/5",
   "2/3","2/3","2/3","2/3","5/7","3/4","3/4","3/4","7/9","7/9","4/5","4/5","17/21","13/16","23/28","43/52"]
assert len(P)==len(Z)==28
bad=good=blocked=0
for (m,j),zs in zip(P,Z):
 n=j+1;z=F(zs);x=m*(j-z)/2;w=max(z,j-z);u=x-w;eta=x*x/n;Theta=z*eta
 margin=min(min(eta/2,w)-max(0,eta-u),u*u/2-Theta+2*min(Theta/2,w*u/2),Theta/2-max(0,Theta-u*u))
 assert 0<z<j and u>0 and margin>0
 assert z<F(n,2) and x<F(m*n,2)
 print(m,j,"z",z,"x=y",x,"min_margin",margin)
 for R in(-1,0,1):
  if not R:good+=1;continue
  G=gcd(m*n,n-m*R)
  roots=[a for a in range(G) if (a*a-a+R)%G==0]
  if not roots:
   # Check actual obstruction modulo a prime, not only modulo G.
   primes=[p for p in range(2,gcd(m,n)+1) if gcd(m,n)%p==0
      and all(p%q for q in range(2,p)) and all((a*a-a+R)%p for a in range(p))]
   assert primes
   bad+=1;continue
  good+=1
  if G!=1:
   assert (m,j,R,G,roots) in [(6,2,1,3,[2]),(5,4,-1,5,[3])]
   assert m%G==n%G==0
  assert gcd(m*n//G,(n-m*R)//G)==1
  if R==-1 or j>=2:blocked+=1
assert (bad,good,blocked)==(24,60,22)
print("arith_impossible",bad,"nonobstructed",good,"all_axis_blocked",blocked)

```
### Output, exit 0
```
4 1 z 1/2 x=y 1 min_margin 1/8
4 2 z 1 x=y 2 min_margin 1/6
4 3 z 4/3 x=y 10/3 min_margin 5/18
4 4 z 5/3 x=y 14/3 min_margin 7/45
5 1 z 1/2 x=y 5/4 min_margin 25/128
5 2 z 1 x=y 5/2 min_margin 5/12
5 3 z 3/2 x=y 15/4 min_margin 15/64
5 4 z 39/19 x=y 185/38 min_margin 769/54872
6 1 z 1/2 x=y 3/2 min_margin 9/32
6 2 z 7/6 x=y 5/2 min_margin 1/72
7 1 z 1/2 x=y 7/4 min_margin 7/32
7 2 z 6/5 x=y 14/5 min_margin 8/125
8 1 z 2/3 x=y 4/3 min_margin 2/27
9 1 z 2/3 x=y 3/2 min_margin 11/72
10 1 z 2/3 x=y 5/3 min_margin 13/54
11 1 z 2/3 x=y 11/6 min_margin 11/72
12 1 z 5/7 x=y 12/7 min_margin 113/686
13 1 z 3/4 x=y 13/8 min_margin 25/512
14 1 z 3/4 x=y 7/4 min_margin 13/128
15 1 z 3/4 x=y 15/8 min_margin 15/128
16 1 z 7/9 x=y 16/9 min_margin 71/1458
17 1 z 7/9 x=y 17/9 min_margin 137/1458
18 1 z 4/5 x=y 9/5 min_margin 1/250
19 1 z 4/5 x=y 19/10 min_margin 41/1000
20 1 z 17/21 x=y 40/21 min_margin 331/18522
21 1 z 13/16 x=y 63/32 min_margin 63/2048
22 1 z 23/28 x=y 55/28 min_margin 313/43904
23 1 z 43/52 x=y 207/104 min_margin 1049/1124864
arith_impossible 24 nonobstructed 60 all_axis_blocked 22

```

## 6. Standard theorems used, precise references
- Dirichlet's theorem on primes in coprime arithmetic progressions. Here fixed integer moduli A/G or m and coprimality proved above. No prime distribution rate or effective least-prime bound used.
- Hasse–Weil bound for smooth geometrically irreducible projective curves over finite fields: |#C(F_q)−(q+1)|≤2g√q. We apply to normalization of plane cubic, genus ≤1. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent* (Hermann, 1948); classical theorem.
- E. Bombieri, "On Exponential Sums in Finite Fields", Amer. J. Math. 88 (1966), 71–105, Theorem 5, DOI https://doi.org/10.2307/2373048; primary article metadata and Russian translation record https://m.mathnet.ru/php/archive.phtml?jrnid=mat&option_lang=eng&paperid=462&wshow=paper . Exact usable modern restatement in primary mathematical research "On the Dimension of Algebraic-Geometric Trace Codes", Mathematics 4(2), 32 (2016), Theorem 5, §3.2 https://www.mdpi.com/2227-7390/4/2/32 and Theorem 5 of "Tracing AG Codes: Toward Meeting the Gilbert–Varshamov Bound", ICALP 2026 https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.68/LIPIcs.ICALP.2026.68.html . The theorem: for smooth projective geometrically irreducible curve C over F_q (characteristic ℓ), and rational f not of form u^ℓ−u over algebraic closure, additive sum over rational nonpole points bounded by (2g−2+t+deg(f)_∞)√q, t number of geometric poles. In the application q is prime, poles at most three, and simple pole proves required non-Artin–Schreier. Finite corrections made separately. This is the only non-elementary finite-field distribution input beyond point count and prime infinitude. 
- General physical Hom-star and conservative strict capacity gate from earlier source checkpoint, not restated as external conjecture. Their already-proved exact integer gates are consumed in §4. 
Remaining: no assertion of complete AOP or novelty relative to every existing asymptotic region; outside strict gate and all other room profiles/general orders require other geometric reductions. No Lean execution. The exact proof gives arithmetic existence within every one of the 60 nonobstructed profiles, not merely an experiment and not a proof of every format satisfying only the room congruence.
