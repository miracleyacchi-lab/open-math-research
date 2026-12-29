# Primitive SL-center divisibility and transfer from verified ceiling to all secants

Status: standalone characteristic-zero proof on the genuinely unrestricted pure-point parameter space. Applies to the generic rank of each tangent dimension, not the rank at every fixed nongeneric tuple. No Lean or AOP completion claim. Archived primary internal source for the three-factor result: [Mixed pure-arm divisibility and rounded joint degrees](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Research/2026-12-06/mixed-pure-arm-congruence/PROOF.md), blob 5192d3453c2620d31e1f55eae79fc5ee6ec1d805, section “Mixed pure-arm theorem, all dimensions,” at zero extra pure arms. The earlier archive treats three factors and also mixed arms; below proves directly the all-factor pure case without importing any mixed hypotheses.

## Divisibility at unrestricted generic pure marks

Let k≥2, V_i=C^{a_i}, V=⊗ V_i, N=∏ a_i, D=1+Σ_i(a_i−1). Use the full affine parameter space X=∏_{j=1}^m ∏_{i=1}^k V_i for m actual pure marks, without restrictions on relations or degeneration. Let W(X) be sum of their literal affine rank-one tangent images and δ its generic codimension. The maximum rank is attained on a nonempty Zariski open of X. Then
    gcd(m,a_i) | δ   for each i.
If δ=0 this is tautological; otherwise work over the rational-function field of X, where the literal polynomial Jacobian has that generic rank. The top exterior line Λ^δ W(X)^⊥ in Λ^δ V* over this field has a nonzero rational representative. Clear common denominators, then divide the gcd of polynomial coordinates in the coordinate UFD, to obtain a polynomial vector w with primitive coordinates. Any other primitive polynomial vector giving the same rational line differs by a nonzero complex constant: at every irreducible prime of the UFD the minimum of coordinate valuations is zero on both, hence the rational scalar relating them has zero valuation everywhere.

Simultaneously acting by g∈SL(V_i) on the i-th factor of every actual mark sends W to gW by equivariance of the literal tangent formula. Here g denotes its tensor extension to V. Hence w(gX) and ρ(g)w(X), with ρ(g)=Λ^δ(g^{-T}), are representatives of the same rational line. Both are primitive: composition with the invertible coordinate substitution preserves the gcd; a constant invertible exterior matrix also preserves the ideal of coordinate common divisors. Thus w(gX)=χ(g)ρ(g)w(X) for a constant nonzero scalar depending on g. Composition shows χ is a character. For elementary g_t=I+tE_{uv}, choose any point X0 with w(X0)≠0. The identity
    ρ(g_t)^{-1}w(g_t X0)=χ(g_t)w(X0)
shows χ(g_t) polynomial in t by choosing one nonzero coordinate of w(X0); both g_t and g_t^{-1} are polynomial in t. Since χ(g_t)χ(g_{-t})=1, it is constant equal to 1 at t=0. Elementary transvections generate SL in dimension at least two, so χ=1. Dimension one is vacuous.

Scaling only x_{ji} by t∈C* does not change the tangent span: the contribution with varied i-th coordinate is unchanged and the other mode terms are multiplied by t. Primitive uniqueness again gives w after this substitution equal to a constant scalar times w. Expanding by degree in x_{ji}, for a generic t distinct powers are distinct; hence w is homogeneous in that block of variables, with common degree in all its nonzero coordinates. Swapping any two actual labels also leaves the tangent span invariant and again changes w by a constant; therefore this degree is the same d_i for all m labels in the i-th factor. The center ζI∈SL(V_i), ζ^{a_i}=1, acts on w(X) by scale ζ^{m d_i} on the argument, and by ζ^{−δ} on Λ^δ V*. Consequently a_i divides m d_i+δ. This implies the gcd claim and its lcm G=lcm_i gcd(m,a_i).

Nothing in the construction uses a fixed special tuple or an equivariant hypothesized conormal polynomial; the primitive representative exists over the actual unrestricted parameter field and exact equivariance is proved. Nongeneric lower ranks themselves need not obey this congruence (e.g. two identical rank-one points in the 2×2 matrix format span one 3-dimensional affine tangent, codimension 1, despite m=a_1=a_2=2).

## Arithmetic promotion using any rigorously verified ceiling

For a nonperfect format set m=floor(N/D), r=m+1, Δ=rD−N>0, and assume the original actual r-term tangent derivative is certified onto. Equivalently in characteristic zero the generic rank is r (the parameter counting lower bound already rules out m). If e_j=jD−dim W_j is generic independence defect, then e_j is an integer nonnegative convex sequence. To verify convexity, choose enough actual points in a common nonempty open where all subset tangent spans realize their generic rank; this is possible because each subset projection comes from the unrestricted product and all rank opens are nonempty. Label permutation makes rank depend only on the subset size, and dimension of subspace sum is submodular. Marginal rank is thus nonincreasing in size, defect increments nondecreasing. e_1=0 (one generic pure affine tangent has dimension D). At ceiling e_r=Δ. If some earlier independent rank s≤m is known, summing nondecreasing increments from s to r gives
    e_m ≤ Δ − ceil(Δ/(r−s)).
In particular s=1 shows any positive floor defect is ≤Δ−1, even when only the ceiling is available. By the divisibility above at m, δ_m=N−mD+e_m is divisible by each gcd(m,a_i), and N−mD separately is divisible by each. Thus G divides e_m. If Δ≤G, the floor is independent, and all ranks follow from independent restriction below m and spanning extension above r. More generally Δ−ceil(Δ/(r−s))<G suffices. For a perfect format a proved spanning r itself implies independent tangent sum there, so no arithmetic promotion is needed.

This is a bridge from a verified ceiling in the exact same format, not a certificate of the ceiling or a statement that a proposed/native Lean H3 root has closed. It applies to AOP in any number of factors once that ceiling is proved.

## A conditional unbounded strict H3 arithmetic family

For odd a≥5 set p=a−2,t=(a−1)/2. Let b≥a p+t with b≡t+1 mod2, and c=(p b+p²+t)/2. These are integral sorted strict rectangular H3 formats because c>b and c<(a−1)(b−1). Direct calculation gives D=a+b+c−2=(a b+a p+t)/2, m=p b, N−mD=b t, Δ=(b+a p+t)/2∈(0,b]. So G contains b, and any rigorously verified r=m+1 ceiling in this family gives all-rank nondefectivity by the previous theorem. Their c is about ((a−2)/2)b, not a bounded near-unbalanced strip. This is an explicit infinite *conditional promotion*, not a stand-alone proof that the requested ceilings are known in every format. For example a=5,b=17 gives c=31,m=51,r=52, Δ=17= b; the strict upper bound is 64 and c>b.

More generally take 2≤u≤a/2, t=floor(a/u), p=a−2, and assume gcd(a,u)|t; choose arbitrarily large b in the congruence class making
    c=((a−u)(a+b−2)+t)/u
integral. Then m=(a−u)b, N−mD=b t, and Δ=((a mod u)b+a p+t)/u≤b for b≥a p+t. Sorted strict c>b and c<(a−1)(b−1) follow from 2≤u≤a/2 and sufficiently large b. This includes odd a≥7 not divisible by 3 with u=3, for which the sparse-osculating divisibility floor test P | p b is NOT met: its P=(u−1)b=2b while p is odd. The upper H3 rank still must be certified by an actual method. This larger family distinguishes the congruence bridge from the earlier sparse floor certificate when a uses these residues.

## Strict curvature at a certified full ceiling and truncated triangular bound (three factors)

Archived primary curvature source: [Full tangent deletion curvature and joint primitive degrees](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Research/2026-12-05/full-tangent-curvature-joint-degrees/PROOF.md), blob 328bd28a39e46226b1f7f54b18937b1a9b7f52e5, Section 1. Its stated nonfull curvature is extended here to the next step even if that step is a full ceiling, by applying the contradiction in the **deleted** configuration.

Use sorted dimensions 3≤a≤b≤c≤(a−1)(b−1), with D=a+b+c−2, W_j generic tangent span, e_j=jD−dim W_j, μ_j=e_j−e_{j−1}. The base e_c=0 follows by taking independent third vectors: c radial first-pair products independent, and quotient of the first-pair tangent along each of them has dimension a+b−2 because the other c−1 products project generically independently to its (a−1)(b−1)-dimensional complement. The radical product subspace tensor C contributes c² and independent quotient tangents contribute c(a+b−2).

Claim: for j−1≥c, if W_{j−1} is proper and μ_{j−1}>0, then μ_j≥μ_{j−1}+1 even if W_j is full. We are using relevant j≤r=ceil(abc/D)≤abc, so radial products can be generically independent. Rank concavity gives μ_j≥μ_{j−1}. Suppose equality μ>0. Write E_j for the relation kernel of the j affine tangent sum, and R_i for its projection to the i-th tangent. On common generic rank charts dim R_i=μ_j. Its joint projection to R_i⊕R_h has dimension e_j−e_{j−2}=2μ and is therefore onto. Thus imposing relation component h=0 leaves the same projection R_i. But this imposed kernel is exactly the relation kernel for the actual tuple with mark h deleted. In particular R_i(X) is rationally independent of every mark other than i: on a pivot chart all Plücker ratios lie in each rational subfield omitting a different other mark, hence in their intersection, the field of the i-th mark alone (equivalently all omitted-coordinate partial derivatives vanish in characteristic zero).

The resulting rational map of one physical mark is equivariant under the full product GL action, by the true tangent formula. On a regular open U of this rational Grassmann map, equality is regular on the open of pairs (g,x) with x,gx∈U, and hence extends there from its rational identity. In particular at any x∈U its own stabilizer preserves R_i. In the affine tangent split the radial line from the three complement-arm spaces; independent stabilizer scaling of the complements has distinct weights, so a stabilizer invariant subspace splits across them. Each complement GL acts transitively on its nonzero vectors, so any nonzero complement component forces the entire complement arm. A transvection adding a multiple of the marked vector gives also the radial line. If every projection were radial only, all relations would be relations among generic independent radial pure products, contradicting μ>0. Therefore at each mark one common whole tangent arm lies in R_i, by label permutation and intersection of generic opens.

By the exact deletion equality, this whole arm also lies in R_i for the actual j−1 tuples. In that **deleted** configuration, differentiate a local kernel section while moving a different factor of mark i. For example if its first arm is all A⊗y_i⊗z_i, choose a relation whose i component is u⊗y_i⊗z_i for arbitrary u∈A; vary y_i along any w∈B. On a constant-rank pivot chart the relation extends locally; the tangent frame can include the first-arm basis, so at the initial point represent this i component solely in that arm. Modulo W_{j−1}, derivatives of all coefficients and all other marked tangents vanish. The derivative gives u⊗w⊗z_i∈W_{j−1}. Doing this at every mark, the generic z_i span C since j−1≥c, contradiction that W_{j−1} is proper. The other two axes follow by permuting roles. This proves strictness at the ceiling without assuming any nonzero ceiling conormal. At the first positive μ increment strictness is automatic.

For nonperfect m=floor(N/D), r=m+1, assume actual r ceiling full, and let any s≥c with s<m have independent original tangents. Put L=m−s and T(u,L)=Σ_{i=0}^{L−1}[u−i]_+. Because W_m is proper by dimension, strict curvature of positive increments yields e_m≤T(μ_m,L). If the floor is defective, the checked primitive congruence gives e_m≥G=lcm_i gcd(m,a_i). Let u(G,L) be the least nonnegative integer u with T(u,L)≥G. Then μ_m≥u(G,L) and strictness at the r ceiling gives Δ=e_r≥G+u(G,L)+1. Thus
    Δ≤G+u(G,L)
suffices to prove all ranks. If no other lower rank is known set s=c. In particular T(u,L)≤u(u+1)/2, giving the simpler Δ≤G+min{u:u(u+1)/2≥G}. A closer verified independent rank s can strengthen the truncated bound, not weaken it. The earlier convex-only bridge remains valid for arbitrary order without this three-factor spanning hypothesis.

## Preferred direct strict-loss proof, all tensor orders (independent audit)

The literature agent supplied a shorter general proof not using differentiability, deleted relation kernels, or the three-factor spanning restriction. Fix any order k. Let R_j be the generic rank of the j-point tangent span, ℓ_j=D−(R_j−R_{j−1}) generic losses. Then ℓ_j=dim(T_x∩W_{j−1}) for distinguished generic x and j−1 other generic marks. If ℓ_j=ℓ_{j+1}>0 while W_{j−1} is proper, fix generic x and j other labels. The intersection of T_x with the span from any j−1 subset of those labels has dimension ℓ_j and lies in the T_x intersection with the full j-label span, of dimension ℓ_{j+1}. They are therefore equal. Replacing labels one at a time gives equality of T_x∩W_{j−1}(Y) and T_x∩W_{j−1}(Y′) for generic independent (x,Y,Y′): all intermediate comparisons are finitely many nonempty opens in the full parameter product. Thus for generic fixed x, the intersection is a fixed nonzero subspace C(x) independent of Y on a dense open.

On the open U of all j−1 tuples of maximum tangent rank the family W_{j−1}(Y) is a morphism to a Grassmannian (constant-rank pivot charts). Containment of C(x) is closed there, so C(x)⊂I=∩_{Y∈U}W_{j−1}(Y). The product GL preserves U and sends each W to its true transformed span, so I is invariant under product GL. The ambient tensor representation is irreducible: the product diagonal torus separates all standard product-basis weights, so an invariant nonzero subspace contains a product-basis vector; separate factor permutations give every product-basis vector. Thus I cannot be nonzero since every W_{j−1}(Y) is proper. This contradiction proves strict increase of positive losses wherever its earlier span is proper. In particular at a nonperfect floor and a certified adjacent full ceiling, all steps through the ceiling satisfy the needed condition. The same triangular and truncated triangular transfers therefore work for any number of factors, starting at any known independent s<m (no s≥c assumption in this preferred proof). The previous archived-curvature variant is retained only for provenance and for its other Hessian/degree implications not used here.

## Exact a=3 and a=5 arithmetic comparison

These counts are exact scans of stated gates, NOT coverage by all existing research and not progress percentages. Window: 3≤b≤120 at a=3, 5≤b≤120 at a=5; strict b<c<(a−1)(b−1). Ignore perfect triples and triples with floor directly certified by the conservative predicate below. The predicate includes the present symbolic physical/sparse rank lemmas, a3 codim2–4 and bidiagonal sign gate, and the a5 e=0/2 deep fractional gate; it does not include all older/native H3 theory or the a5 independent lane's developing research. For the remaining floor candidates compare Δ≤G, plain triangular, truncated with only s=c, and truncated with the greatest s<m certified by that predicate. The counts of arithmetic promotions (each CONDITIONAL on a true upper rank) are respectively:
* a=3: 6903 total, 147 perfect, 2993 direct nonperfect floors, then 87 / 114 / 114 / 127 candidates. The same local predicate independently verifies ceilings of 3 of the final 127.
* a=5: 21170 total, 453 perfect, 3729 direct nonperfect floors, then 402 / 629 / 630 / 661 candidates. The same local predicate independently verifies ceilings of 71 of the final 661.

Examples where truncated arithmetic plus actual neighboring-rank theorems certifies both critical ranks but using s=c would fail: (3,75,126), m=140, actual s=139, G=70, Δ=132, and actual r=141. In the a3 bidiagonal gate at s=139, P=11, (c+1)/(r′−c+2)=127/15≥ceil(75/11)=7, giving independence; at r=141, P=9, 127/17≤floor(75/9)=8, giving spanning. At m=140, P=10 gives mixed signs, so the original bidiagonal block alone does not certify the floor; L=1 gives u=70 and Δ≤140. Likewise (3,91,148), m=168,s=167,G=84,Δ=156,u=84; and (5,19,63), m=70,s=69,G=35,Δ=50,u=35, have both adjacent actual endpoints certified by the indicated local predicates. These are rigorous examples under these mathematical lemmas, not assertions of novelty against all alternative methods.

~~~python
from math import gcd,lcm,isqrt

def direct(a,b,c,r):
    p=a-2; L=b+p; d=a*b-L-r; P=p+d
    if d<0: return False
    if (p*b)%P==0 or b//P>=max(1,p-1,(2*p+3)*d-2): return True
    if a==3:
        if (d==2 and b>=6) or (d==3 and b>=8) or (d==4 and b>=10):
            return True
        g=r-c; w=c+1; v=g+2
        return g>=0 and (w<=(b//P)*v or w>=((b+P-1)//P)*v)
    if not 2<=d<=b-2: return False
    l,e=divmod(L+d,d)
    if e==0: return True
    if e!=2 or e>min(a-3,b-d-1): return False
    q,h=divmod(d-e,e)
    return l+1+(q+(h>0))*l<=b

def required(G,L):
    u=0
    while True:
        j=min(u,L)
        if j*u-j*(j-1)//2>=G: return u
        u+=1

def scan(a):
    total=perfect=proved=knownceil=0
    counts=[0]*4
    for b in range(a,121):
        for c in range(b+1,(a-1)*(b-1)):
            total+=1
            N=a*b*c; D=a+b+c-2; m,rem=divmod(N,D); r=m+1
            if not rem:
                perfect+=1; continue
            s=next((k for k in range(m,c,-1) if direct(a,b,c,k)),c)
            if s==m:
                proved+=1; continue
            G=lcm(gcd(m,a),gcd(m,b),gcd(m,c)); Delta=r*D-N
            u=(isqrt(8*G+1)-1)//2
            if u*(u+1)//2<G: u+=1
            passes=[Delta<=G,Delta<=G+u,Delta<=G+required(G,m-c),
                    Delta<=G+required(G,m-s)]
            for i,hit in enumerate(passes): counts[i]+=hit
            knownceil+=passes[-1] and direct(a,b,c,r)
    return total,perfect,proved,counts,knownceil
assert scan(3)==(6903,147,2993,[87,114,114,127],3)
assert scan(5)==(21170,453,3729,[402,629,630,661],71)
~~~

## Rank-by-rank gcd refinement with actual full ceiling

The same tail can be filtered by every intermediate divisibility, a variant of the archived cross-count DP with the true full ceiling held fixed and no Hessian/degree prerequisites. Let Δ=e_r be known from the actual ceiling, m=r−1, and s any certified independent rank. A positive tail through r has at most n_Δ positive losses, where n_Δ is the largest integer n with n(n+1)/2≤Δ: the losses are positive integers strictly increasing through r, so any longer tail would exceed Δ. Therefore e_j=0 at j=max(s,r−n_Δ). From there keep states (e_j,ℓ_j) with nonnegative e_j at most Δ, e_j divisible by G_j=lcm_i gcd(j,a_i), losses zero when e_j=0, and strict increase of positive losses. Each actual unknown floor state would occur in this integer relaxation. Per e_j store the minimum reachable ℓ_j; a smaller last loss cannot hurt future feasibility. For each previously reachable e set threshold e+ℓ+1 at which it may precede a positive new e′. The largest eligible e minimizes the new loss e′−e; a prefix sweep over thresholds therefore gives exact O(Δ) transitions per rank. At r require e_r=Δ and e_m>0, with Δ−e_m≥ℓ_m+1. If no relaxed history survives, the floor is independent. This uses rank-specific generic SL congruence, not a claim that every abstract history is realizable.

In the same a3/a5 window and conservative direct-predicate comparison as above, this DP gives 135 and 717 conditional promotion candidates instead of triangular/truncated 127 and 661; actual local ceilings in those cohorts number 3 and 73. The two exact extra a5 cases compared with the truncated triangular gate are:
* (5,82,198), m286,r287, Δ41, G_286=22. Here P=41 at r divides p b=246, so the physical osculating sparse theorem certifies the true full ceiling. A hypothetical floor defect has e286=22. Strict last loss bounds μ286≤18, hence e285≥4, and G285=15 forces e285=15, so μ286=7. Thus e284 is one of 10,12,14 (G284=2 and μ285≤6). If e284=14 then μ285=1 contradicts earlier positive strictness. At e284=12 we would have μ285=3, making e284≤1+2=3, impossible. For e284=10, μ285=5, equality in e284≤1+2+3+4 forces precisely four positive losses 1,2,3,4 at ranks 281–284; this gives e282=3, contradicting G282=6. Thus the floor is independent.
* (5,112,303), m405,r406, Δ28, G405=15. Here P=42 at r divides p b=336, again certifying the true full ceiling. A hypothetical e405=15 forces positive e404≥2e405−Δ+1=3, but G404=404, impossible since e404<e405.

Exact arithmetic replay supplements the scan above:
~~~python
def dp(a,b,c,m,s,Delta):
    r=m+1; tail=(isqrt(8*Delta+1)-1)//2
    cur=[-1]*(Delta+1); cur[0]=0
    for j in range(max(s,r-tail)+1,m+1):
        thr=[-1]*(Delta+1)
        for e,u in enumerate(cur):
            if u>=0 and e+u+1<=Delta:
                thr[e+u+1]=max(thr[e+u+1],e)
        G=lcm(gcd(j,a),gcd(j,b),gcd(j,c))
        nxt=[-1]*(Delta+1); nxt[0]=0; p=-1
        for e in range(1,Delta+1):
            p=max(p,thr[e])
            if e%G==0 and p>=0: nxt[e]=e-p
        cur=nxt
    return not any(cur[e]>=0 and Delta-e>=cur[e]+1 for e in range(1,Delta))

def scan_dp(a):
    gates=extras=knownceil=knownextras=0
    for b in range(a,121):
        for c in range(b+1,(a-1)*(b-1)):
            N=a*b*c; D=a+b+c-2; m,rem=divmod(N,D); r=m+1
            if not rem or direct(a,b,c,m): continue
            s=next((k for k in range(m-1,c,-1) if direct(a,b,c,k)),c)
            G=lcm(gcd(m,a),gcd(m,b),gcd(m,c)); Delta=r*D-N
            base=Delta<=G+required(G,m-s)
            if dp(a,b,c,m,s,Delta):
                gates+=1; extras+=not base
                if direct(a,b,c,r):
                    knownceil+=1; knownextras+=not base
    return gates,extras,knownceil,knownextras
assert scan_dp(3)==(135,8,3,0)
assert scan_dp(5)==(717,56,73,2)
~~~
