# RECT-H3: cycle-space packing of arbitrary marked residual dimension

Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3: all 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)), D=2abc+1, fixed common integer factors before universal T. Partial paper proof, not full H3. Fixed predecessor 297b11ca6b5679ab3f9f408b16290384a85665ef, grouped-last-marked-round/PROOF.md blob 898ef3eb70c625e0ce9ed4f4ed988967e75744c6. Sampled main 8f2d3d39e0b0da5db4c084934fd7764970418fbf; comparison from predecessor: 3 commits, 5 paths, all Erdos1052. Official reduction PR #186426 merged at 2bebd586f54a0a8c17f33664078a15ab4026038f. H3.R1.H1 proved, H3.R1.H2 open.

## Marked grouping theorem
Let X=C^(l+1), Z=C^d, n=l(d-1)-j+1, 1<=j<=d-1. For n marked pairs let V_i be forms F with F(x_i,-)=F(-,z_i)=0 and F(x_k,z_k)=0 for every k. Generic dimension is j by independent rank-one cuts in the l(d-1)-dimensional quotient. For any g>=2, if
    d>=gj, l>=j(g-1)+ceil((g-1)/(2j-1)),
one common evaluation x0 makes the map (F_i)_i -> sum_i F_i(x0,-) injective on any selected group of g marks. In particular one actual extra third arm kills the group. For j=2, g>=3 there is a sharper sufficient condition d>=2g, l>=g+1.

### General graph proof
Retain a bipartite support graph on l+1 rows and d columns. Use j simple 2g-cycles sharing exactly one row o and otherwise disjoint vertices. There are 1+j(g-1) visible rows and gj visible columns. The anchor has 2j neighboring columns. Add v=ceil((g-1)/(2j-1)) new row vertices; choose positive k_s<=2j-1 summing to g-1. Join each added row s to k_s+1 distinct anchor neighbors including a common c*. Attach all remaining vertices as leaves. The graph is connected. Its circulation space has basis the j visible cycles and g-1 four-cycles (o,s,c*,c) for the new rows and their neighbors c!=c*. Independence follows from unique edges (each new-row edge to c!=c*, and each visible cycle's nonanchor row edge). Count: |E|=l+d+j+g-1; cycle rank |E|-|V|+1=j+g-1. The complement of E has exactly n-g entries.

Use those missing entries as n-g coordinate marks. At the selected g marks set x_i(r)=1 on visible/padding rows, x_i(s) generic nonzero on new rows, z_i(c) generic nonzero. Coordinate cuts force support on E. Scaling F_i(r,c) by x_i(r)z_i(c) turns both tangent equations into zero row/column sums. Other selected mark k imposes the linear functional with coefficients x_k(r)/x_i(r)*z_k(c)/z_i(c) on this circulation space. It kills every visible cycle since x_k/x_i=1 on visible rows. On added cycle (o,s,c*,c) its value up to sign is
    (1-x_k(s)/x_i(s))*(z_k(c)/z_i(c)-z_k(c*)/z_i(c*)).
For each fixed i the g-1 by g-1 matrix on added cycles is generically invertible: partition k!=i into groups of k_s, specialize x_i(s)=1, x_k(s)=2 at assigned s and 1 otherwise. Set z_i=1 and within group s choose z_k(c*)=1, z_k(c)=2 at its assigned column and 1 at other chosen columns. This gives diagonal blocks with nonzero diagonals and zero cross-blocks. Hence intersecting nonempty opens over i kills exactly the added cycles. The residual V_i is the j visible flows scaled back.

Take x0=0 at o, distinct nonzero values at all other visible rows and zero on the remaining rows. On a visible cycle the evaluated scaled flow at column c is (x0(r)-x0(r'))/z_i(c), up to fixed sign. All differences are nonzero. On each g-column block the g evaluated vectors are independent by generic nonsingularity of (1/z_i(c)), e.g. Vandermonde. Blocks have disjoint columns, hence all gj vectors independent. All conditions hold in the same irreducible mark parameter space, by products of nonzero minors. The injection condition is open in the original parameter space of all marks and x0 (rank of combined constraints). Permute indices and intersect opens for all groups; smaller groups extend to a g-group. This gives actual common factors, not independently selected replacements.

### Sharper j=2 via a doubled cycle
Use g disjoint coordinate 2-planes W_r in Z*. Assign g+1 active rows after row 0 the planes W_0,...,W_{g-1},W_0; inactive rows have coordinate lines. Place coordinate non-target marks outside the assigned plane/line in each of these l rows, exactly l(d-1)-(g+1)=n-g marks. Let V be g by (g+1) with columns e_r+2e_(r+1 mod g) and last column e_0+3e_1. Every g-column minor is nonzero: deleting a doubled edge leaves a weighted cycle with determinant 1 +/- 2^g or 1 +/- 3*2^(g-1); deleting any other edge leaves trees attached to a doubled edge, pivot leaves and use the 2x2 determinant 1. Thus ker V is one-dimensional with full support.

Set selected x_i=(1,V_i,0), z_i on each plane=(1,t_i), with distinct nonzero t_i, nonzero on inactive lines. For F_i each active row is alpha_ir*(-t_i,1) in its plane, inactive rows vanish, row 0 is minus the V_i-weighted sum. Other selected cuts are (t_k-t_i)*((V alpha_i)_k-(V alpha_i)_i). Hence V alpha_i is constant and the residual dimension is two. If the sum of F_i(e0,-) is zero, each ordinary plane has two independent endpoint lines, so their contributions vanish separately. The doubled plane has the same two independent lines and each endpoint's combined contribution vanishes. Hence F_i(e0,-)=0 separately and each i has at least one incident undoubled edge with alpha_ir=0. The evaluation gives (V alpha_i)_i=0 by summing plane coefficients. Thus V alpha_i=0, and the full-support kernel and zero coordinate force alpha_i=0. This proves group injectivity, with the same openness argument as above.

## Obstruction to the old moment-curve method
For the prior specialization x_i=(1,t_i,...,t_i^l), z_i=(1,t_i^l,...,t_i^{l(d-1)}), write P=prod(T-t_k), Q_i=P/(T-t_i). If j>=2 then the nonzero residual vector T^b Q_i-t_i T^(b-1)Q_i=T^(b-1)P (1<=b<j) corresponds to (s-t_i)(u-t_i^l)G_b(s,u), with G_b independent of i. At any common x0 its evaluation has form A_b-t_i B_b-t_i^l C_b+t_i^(l+1)D_b with four fixed vectors. For g>=5 the g evaluations are dependent. Therefore injectivity for g>=5 is impossible under that exact specialization, regardless of P or x0. This is not an obstruction to generic grouping or to H3; the graph proof escapes it.

## Local pencil and global gluing
For A,B,d>=2, 1<=n<=min(B,Ad), normalize independent middle marks to coordinates. Unmarked conormal dimension q=Ad-n; marked p=max(0,q-A-d+2). For p>0 write p=h(d-1)+j, 1<=j<=d-1, l=A-h-1. Let C(s)=ceil(sn(d-1)/d) if n>=d, sn otherwise. One safe sufficient local cost is
    t >= U + min(C(h+1), C(h)+ceil(n/g)),
    U=(B-n)*ceil(q/d),
with g from the new bounds or the previous grouping rules; M=0 if p=0. The U cost follows by imposing ceil(q/d) common first evaluations in each unmarked column, then generic rank-one cuts in the quotient. The C(h) evaluations impose h common first directions on all marked columns, by the mixed strip lemma (predecessor 30fb4aae83978f1d9e04583fd6a597683845d960): in S<=d rows, retain floor(Sn/d) product directions with full-spark first vectors, independent middle vectors on cyclic d-element supports (Hall by counting d edges per left, <=S per right); use dual middle and annihilator first evaluations. Each column's at most S independent first vectors force each remaining covector to annihilate d independent z_i on its support. Thus cost Sn-floor(Sn/d); split h into d-row strips and remainder. Quotienting by the h common first directions leaves l+1 dimensions and n=l(d-1)-j+1, so the new theorem handles the last round. All conditions are nonempty opens in the same parameter space. The previous packed unmarked bound may improve U, but is not needed here.

For (a,b,c)=(6,13,39), r=55, axes (A,B,C)=(6,39,13), split into (d,n)=(5,21),(8,34). The latter q=14,p=2,l=5,g=4, U=10,M=9, so 19<=21 outside arms suffice. The former q=9,p=0, 34 outside arms suffice by the exact finite-field test below. Local full rank on each block is a nonempty open in the same block-supported mark space (projection onto inside full marks and outside third-arm factors is surjective). Intersect opens. The original abc minor is nonzero and total degree <=2abc, so the grid {0,...,2abc} yields the official integer factors before universal T.

## Reproduction (Python 3 + numpy, exact arithmetic modulo 1009)
```python
import numpy as np
P=1009
rng=np.random.default_rng(46129)
def ker(M):
    M=np.array(M,dtype=np.int64)%P
    m,n=M.shape;piv=[];r=0
    for j in range(n):
        if r==m:break
        ks=np.flatnonzero(M[r:,j])
        if not len(ks):continue
        k=r+int(ks[0]);M[[r,k]]=M[[k,r]]
        M[r]=M[r]*pow(int(M[r,j]),-1,P)%P
        for k in range(m):
            if k!=r:M[k]=(M[k]-M[k,j]*M[r])%P
        piv.append(j);r+=1
    free=[j for j in range(n) if j not in piv]
    K=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):
        K[i,j]=1
        for k,p in enumerate(piv):K[i,p]=-M[k,j]%P
    return K
def local(A,B,d,n,t,g=0):
    X=rng.integers(0,P,(n,A),dtype=np.int64)
    Z=rng.integers(0,P,(n,d),dtype=np.int64)
    base=ker(np.einsum('ia,iz->iaz',X,Z).reshape(n,A*d))
    assert len(base)==A*d-n
    cols=[]
    p=max(0,(A-1)*(d-1)-n+1)
    for i in range(n):
        L=np.concatenate([np.kron(X[i:i+1],np.eye(d,dtype=np.int64)),np.kron(np.eye(A,dtype=np.int64),Z[i:i+1])])
        K=ker(L@base.T%P)@base%P;assert len(K)==p
        cols.append(K.reshape(-1,A,d))
    cols.extend([base.reshape(-1,A,d)]*(B-n))
    arms=[]
    if g:
        x=rng.integers(0,P,A,dtype=np.int64)
        for k in range(0,n,g):
            y=np.zeros(B,dtype=np.int64);y[k:min(k+g,n)]=1
            arms.append((x,y))
        for i in range(n,B):
            for _ in range((len(base)+d-1)//d):
                y=np.zeros(B,dtype=np.int64);y[i]=1
                arms.append((rng.integers(0,P,A,dtype=np.int64),y))
    assert len(arms)<=t
    while len(arms)<t:arms.append((rng.integers(0,P,A,dtype=np.int64),rng.integers(0,P,B,dtype=np.int64)))
    M=np.concatenate([np.concatenate([(K.transpose(0,2,1)@x*y[i]).T%P for i,K in enumerate(cols)],axis=1) for x,y in arms])
    assert len(ker(M))==0
    print(A,B,d,n,'full rank',A*B*d)
local(6,39,5,21,34)
local(6,39,8,34,19,4)
local(7,53,10,53,11,5)
local(8,54,9,54,18,3)
```
Executed exact tests in separate local implementations: general graph 10/10 (including l=31,d=35,j=5,g=7); doubled graph 9/9 (up to g=16); local conormal ranks 162/162,138/138,106/106,162/162; full actual Jacobian ranks 1170,1872,3710,3888. Selected prior-rule comparison a<=b<=15: 4745 formats, 2773 old, 2774 new, added (6,13,39); not overall progress or novelty count. Larger max-a=20 scan timed out, no result reported. These samples are not the basis of the general proof.

Remaining: arbitrary grouping below row thresholds, exact joint rounding, intermediate/undermarked cases, and arbitrary c. No Lean/checker/official submission, no full-repo storage guard or literature priority claim. Sources: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 ; https://github.com/lefttosolve2/open-math-agents/pull/186426 .
