# Rectangular H3, audit 07: projective rank and the high-flank record

2026-12-16. Exact target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Frozen integration: 406860f29b06ae98dba887dbedf753496ea0803d.
PROJECTIVE_RECORD, PROJECTIVE_COVER and projective_cover.py: fc29f194675232a073a87817aef5ecbf99bffc40, in Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25.
FOLDED_CROSSES and HIGHER: e4a9da0519249347ba7059daf27d2121e06b2634, in the corresponding 2026-12-16 workstreams.
This is an independent mathematical audit and general local rank lemma, not a claim of independent closure of every dependency or official acceptance.

## 1. Sharp projective interpolation rank

For a>=d>=1, n>=1, general surjective F:C^a→C^d and general vectors x_i, the map A↦(A x_i mod C F x_i)_i has rank exactly min(n(d-1),ad-1). This strengthens the sufficient independence statement of PROJECTIVE_RECORD §1 by also treating the saturated case.

For n<=a, use independence of the vectors. Otherwise let v=n-a, X=[x_i], Z=FX and W an n-by-v basis matrix of ker X. Dual dependencies are matrices Φ=WΨ with each φ_i Z_i=0. The constraint rows on Ψ are w_i⊗Z_i, whose sum is zero by ZW=0. Their rank is at most m=min(vd,n-1).

To attain m, partition the v-by-d rectangle into m nonempty row rectangles. This is possible since v+d-1<=m<=vd: start with the d singleton cells of the first row and the v-1 remaining full rows, then split any nonsingleton row rectangle. For each piece {i}×J choose w=e_i^T and z=sum_{j in J} e_j. The m products have disjoint supports and their sum is the all-ones rectangle. Add the pair (all-ones row, negative all-ones column), and zero pairs to reach n. W has column rank v; Z has row rank d by the first-row singletons; ZW=0. The product rank is m. Take X a quotient by im W and factor Z=FX; F is onto. In a kernel-basis chart the nonzero minor is open in (X,F). The full-rank parameter space is irreducible, so this open meets the open where all Z_i are nonzero; zero padding is only used to witness product rank. Hence generic dual dependence dimension vd-m, and the claimed rank follows by subtraction. The same statement holds with any fixed independent initial k<=min(a,n) vectors by simultaneous GL(a) action. Thus the original independence threshold is exact. No finite tests are needed in the proof.

## 2. Exact local nullity and flow

For output l with d'=q_l and input j != l, the k anchors give k(d'-1) independent constraints. The a-q_j owner constraints on maps satisfying the anchor conditions, modulo the line of F, have rank min((a-q_j)(d'-1),(a-k)d'+k-1). Their dual is the local map Φ_j of PROJECTIVE_RECORD. Its generic nullity is therefore max(0,(k-q_j)(d'-1)-(a-1)). This obstruction pertains to the actual column specialization, not arbitrary H3 witnesses. For d'=1 all owner covectors vanish.

For d'>=2 the coordinate-witness argument works with output-dependent capacities P_j=min(q_j,k-1), U_j=min(a-k,a-q_j), D_j=min(a-d',a-1-max(0,k-q_j)(d'-1)), all D_j>=0. Two integral demands are (k-1)^2 and (k-1)d'(a-k). The exact two-demand network cuts are the sums over j!=l of min(P_j,D_j), min(U_j,D_j), min(P_j+U_j,D_j) compared with the first demand, second demand and their sum. This is the source→two demand vertices→column vertices→sink max-flow condition. The original uniform capacities imply these conditions.

Given an allocation p_j,u_j, omit those anchor/tail coordinates. The remaining a'=a-p_j-u_j>=d' coordinates contain a-q_j-u_j owners, between 0 and a' by p_j<=q_j. Including k-p_j anchors gives n'=a'+k-q_j projective marks. The bound a'-1>=max(0,k-q_j)(d'-1) gives independence by §1. Add omitted anchors and the u_j owners with unit coefficients on their own tail slots. Their new projective constraints are free on the respective columns, and the projection F x of each tail owner can be prescribed by the remaining surjective F. Thus the local annihilator contains the required anchor coordinate lines and arbitrary chosen tail directions. Cyclically distribute visits across the k-1 anchor and a-k tail coordinates; each anchor gets at least k-1 visits and each tail at least (k-1)d' visits. Since Y_s vanishing at l has dimension k-1 and any k-1 further evaluations are generically independent, these tests span the dual list space. For the tails group the visits in d' batches of size k-1, choosing one basis direction per batch. This audits the original coordinate-witness route, not an enlargement of the globally covered region.

## 3. Actual quotient differential

At the coordinate-owner point the outside pair products are independent. Fix a complement to their span and use the free quotient frame to keep its values on this complement constant during a single owner variation. Differentiating Φ(R)=0 gives δΦ(R)=-Φ(δR). A second-factor variation of a column-j owner toward column l, or a first-factor variation of a column-l owner, has image only in V_l. This explicitly justifies separating the output components, rather than assuming independent tangent images.

Free frame variations force each column's annihilator into ker F_j. Owner variations impose exactly the projective constraints; row reparametrizations fixing Y_s, with infinitesimal form y↦ℓ(y)e_l and ℓ|Y_s=0, give the scalar-list constraints. Membership in the common recorded domain gives the tail-list constraints. The common hyperplane is the sum of the owner equations. The construction in §2 makes the resulting list zero and kills every owner covector. The per-output success sets are nonempty opens of the same irreducible actual owner/frame/selected-mark space and intersect. Hence the joint differential is onto, giving characteristic-zero dominance. Divide by the k selected radial images, lifting maps from a complement and choosing a frame, to obtain the full-domain record. All row reparametrizations fix the marked and shared cells. This audits PROJECTIVE_RECORD; downstream HIGHER contact geometry and the geometric width exit are not all independently reproved.

## 4. Exact interval replay

Scope after inherited exits: 25<=a<=47, 4<=b/a<=400, c>L+b and E>3b. The scalar difference formula in PROJECTIVE_COVER §2 follows by differentiating HIGHER (4); the bound on its maximum follows from y+T/y>=2 sqrt(T). Instead of rounding a square root downward, use an equivalent rational test: for M>=0, s,u,T>0 and 0<lambda<1, the inequality M>=lambda (s-sqrt(T))_+^2/((1-lambda)u) is automatic if T>=s^2; else set h=s^2+T-M(1-lambda)u/lambda. It holds iff h<=0 or h^2<=4s^2T. Squaring is used only when h>0. Negative M fails.

The independent Python Fraction replay, using exact two-demand cuts, returned 1172 outer leaves: 216 empty, 92 width, 862 projective, 2 Q-split leaves with 32 subcells, maximum depth 10. The independent endpoint recalculation passed 100 groups and 1400 small-Y checks. The rectangle witness was checked for 11250 partitions with v,d<=15. Direct finite-field rank verification, prime 1009, seed 7072026, a<=9, 1<=d<=a, 1<=n<=2a+3, succeeded on 705/705 cases (434 independent and 271 saturated), no failed draw. These finite tests support the proved lemma, not a universal assertion by sampling.

The following compact independent exact interval replay reproduces the 1172-leaf calculation (the full local script also contains the endpoint and modular rank tests).

~~~python
from fractions import Fraction as F
from math import ceil, floor
from collections import Counter

def penalty_ok(M,l,u,s,T):
    if M<0: return False
    if T>=s*s: return True
    h=s*s+T-M*(1-l)*u/l
    return h<=0 or h*h<=4*s*s*T

def certify(A0,A1,x0,x1,s,lo,hi):
    A0,A1,x0,x1,lo,hi=map(F,(A0,A1,x0,x1,lo,hi))
    Lmin=1+x0-2/A0; Lmax=1+x1-2/A1
    q0=max(lo,F(s),3/(1+(1-2/A1)/x0))
    q1=min(hi,A1/(3+2*(1-2/A0)/x1),s+1-s*(s+1)/(A1*Lmax))
    if q0>=q1 or A1<3*s+1: return 'empty'
    W=s*(s-1)
    if s>=8 and (q1-s)**2*A1*Lmax+2*W*(q1-s)<=3*W: return 'width'
    bmin=A0*x0; gam=1+1/x0; K=ceil(q1*gam)
    xi=min((q1*gam+1/bmin)/A0,1/(2+1/gam))
    U=xi/(1-2*xi); u=q0-1
    assert u>max(U,1)
    k=ceil(q1+1+max(U,1/u))
    if not(3<=k<A0 and bmin>2*k-2): return None
    lam=(A1+max(k,K-1)-3)/(A0*Lmin)
    if not 0<lam<1: return None
    M=k*(bmin-2*k+2)/(bmin-k+1)-q1-1-1/u
    if not penalty_ok(M,lam,u,q1-1,1+(u/U-1)/lam): return None
    d0=max(3,q0*(1+(1-2/A0)/x1))+k/(A1*x1)
    d1=q1*(1+(1-2/A1)/x0)+k/bmin
    assert d0<d1
    for j in range(floor(d0),ceil(d1)):
        d=j+1
        if d>A0: return None
        alpha=max(0,d0-j); assert alpha<=1
        caps=[]
        for qj in (j,j+1):
            joint=min(A0-d,A0-1-max(0,k-qj)*(d-1))
            if joint<0: return None
            p=min(qj,k-1); v=min(A0-k,A0-qj)
            caps.append((min(joint,p),min(joint,v),min(joint,p+v)))
        req=((k-1)**2,(k-1)*d*(A1-k),(k-1)*((k-1)+d*(A1-k)))
        for l,h,r in zip(*caps,req):
            assert l<=h
            if bmin*(l+alpha*(h-l))-h<r: return None
    return 'projective'

def replay():
    counts=Counter(); maxdepth=0
    stack=[(25,47,F(x),F(z),s,0) for s in range(2,16) for x,z in ((4,8),(8,16),(16,32),(32,64),(64,128),(128,256),(256,400))]
    while stack:
        a,A,x,z,s,depth=stack.pop(); maxdepth=max(maxdepth,depth)
        label=certify(a,A,x,z,s,s,s+1)
        if label:
            counts[label]+=1; continue
        if a==A and z-x<x/8:
            parts=[certify(a,A,x,z,s,s+F(j,16),s+F(j+1,16)) for j in range(16)]
            if all(parts):
                counts['Q_split']+=1; counts['subcells']+=16
                continue
        assert depth<24
        if A>a and (A+1)*x>a*z:
            m=(a+A)//2
            stack.extend(((a,m,x,z,s,depth+1),(m+1,A,x,z,s,depth+1)))
        else:
            y=(x+z)/2
            stack.extend(((a,A,x,y,s,depth+1),(a,A,y,z,s,depth+1)))
    print(dict(sorted(counts.items())),maxdepth)
    assert counts==Counter({'Q_split':2,'empty':216,'projective':862,'subcells':32,'width':92})

if __name__=='__main__': replay()
~~~

Full local script SHA256 e015e454a270942d8af360b407b8b0f44f072629cefef1c6a877ebe89b8568ba, log SHA256 a83ca6e5642511aa0c11783f8a38b4a6e648a94884e35fc72c6e4b794ab8761d.

## 5. Status

Official H3 strict range, grid bound D=2abc+1 and quantifier order unchanged. The integration has an additional separate inclusive-boundary proof. R1.H1 proved, R1.H2 open; reduction PR #186426 merged 2026-12-11. Paper coverage is complete according to the frozen integration, but its independent audit is not complete. BRAID_WINDOW, CENTERED, UPPER47, the remaining geometric dependencies of HIGHER/FORTYEIGHT and other axis proofs remain to audit. Previous auxiliary-matrix replay 1547/4304 unchanged; rational leaves and the local rank tests are a distinct count. No H2 change, Lean code change, official checker or submission. Novelty relative to all literature and parallel work not established. Third-party review not performed.
