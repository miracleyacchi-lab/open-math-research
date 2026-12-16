# RECT-H3 audit 13: weighted evaluation rigidity and exterior incidence

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Official range: integers 4 <= a <= b < c < (a-1)(b-1), r=ceil(abc/(a+b+c-2)), with full affine tangent span at r triples of factors with coordinates in {0,...,2abc}. The integrated manuscript claims full coverage; this audit does not certify all its dependencies or official acceptance.

Frozen dependencies:
- PROOF.md and DEPENDENCIES.md, 406860f29b06ae98dba887dbedf753496ea0803d, Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3.
- DEEP_CLUSTER.md, PARITY_FREE_PEELING.md, NEGATIVE_BEYOND.md, e4a9da0519249347ba7059daf27d2121e06b2634, Friedland/Workstreams/RECT-H3/2026-12-15/contact-planes-and-global-negative-peeling.
- Ledger at 947d3dbe7ae5ee28817d1d544dba9af753ea113d (Wave 32; Lean receipts not independently checked here).

## 1. Weighted evaluation intersection rigidity

Let X be a complex vector space of dimension a and x_j, j=1,...,N, span X. Suppose no nonzero quadratic form of symmetric matrix rank at most four vanishes on all x_j. For general first factors this holds for a>=4 and N>=4a-6: the projective rank-at-most-four symmetric locus has dimension 4a-7, and for each nonzero quadratic each independently chosen projective point must lie in a proper hypersurface. The incidence projection cannot dominate. For a<=3 the full quadratic evaluation condition suffices.

Let A,B be subspaces of X*, of dimensions g,h, and D=A intersection B. For arbitrary nonzero weights alpha_j,beta_j (even weights depending on all point data) let lambda_j=alpha_j/beta_j, ev denote evaluation on the x_j, and put

q = dim(diag(alpha) ev(A) intersection diag(beta) ev(B)),
D_z = {f in D : f(x_j)=0 whenever lambda_j != z},
Q = max over nonzero z of dim D_z.

Then Q <= q <= max(1,Q). In particular if Q>=2, q=Q. For generic first factors relative to fixed D, d=dim D and M=maximum multiplicity of the lambda_j, Q=max(0,d-N+M). Thus M<=N-d+1 suffices for q<=1; pairwise distinct ratios are a special case.

Proof: f in D_z gives a common word via lambda_j f(x_j)=z f(x_j). Conversely, if q>=2 take two independent common words with representatives f_1,f_2 in A and m_1,m_2 in B. The quadratic f_1 m_2-f_2 m_1 vanishes at every x_j and has symmetric rank at most four. It is zero identically. Since f_1,f_2 are independent linear forms, unique factorization gives m_1=z f_1 and m_2=z f_2 for a nonzero scalar z. Applying the same argument to every additional word paired with an independent one gives the same scalar. The whole common space is exactly diag(alpha) ev(D_z). For generic points every subset imposes min(d, size) conditions on D, simultaneously by the finite intersection of nonempty opens. This proves the formula. No assertion of global H3 follows from this lemma alone.

## 2. Sharper exterior-incidence estimate for DEEP_CLUSTER

Fix generic interior data and exterior first factors. In the notation of the frozen paper, let I be a minimal dependent set of m>=2 nonzero matrices F_i, and let the individual fixed linear spaces have dimensions at most N+d_i. Assume the frozen individual fixed-test hypotheses, so each F_i kills its own s_i first and second marks. On the irreducible projectivized constant-rank kernel bundle, permutation of exterior labels preserves the system. Thus the generic ranks for any given sublist are uniform at all exterior positions; a nonconstant coefficient ratio in the unique projective relation is pairwise distinct on a dense open (the equality locus for every pair is proper by permutation symmetry). Fixing generic first factors preserves dominance if there were generic surviving solutions.

Take two indices i,j with such a varying ratio. Write g_i=a-s_i, g_j=a-s_j and beta for the dimension of the intersection of their second-mark annihilators (b-s_i-s_j for independent disjoint marks). The first weighted evaluation joint matrix has rank >=g_i+g_j-1 by section 1. Select n independent rows, max(g_i,g_j)<=n<=g_i+g_j-1; each individual evaluation is injective on the selected rows by genericity of first factors, so their intersection has dimension g_i+g_j-n. Fix the other m-2 matrices and the projective relation coefficients at the selected positions, costing at most (m-1)n parameters. The two selected matrices have homogeneous freedom at most beta*(g_i+g_j-n) by the tensor intersection identity, and both evaluation maps are injective.

Discard the exceptional sum constraint in the dependent stratum. The enlarged incidence is invariant under independent nonzero scalings of all m matrices. Passing to projective tuples removes m parameters, rather than only one. Each exterior second factor costs m-1 independent homogeneous equations, since the evaluation rank is m-1 everywhere on the chosen stratum. The relative dimension of the projected bad locus is therefore at most

-N + sum_{l in I excluding i,j} d_l + (m-1)n + beta*(g_i+g_j-n) - m.

All choices of the selected positions are finite. The bound is affine in n, so choose n=g_i+g_j-1 if beta>=m-1, or n=max(g_i,g_j) otherwise. For equal s and beta=b-2s, the former choice improves the previous bound -N+L+(m-1)(2(a-s)-1)+b-2s-1 by at least d_i+d_j+m-1 since sum d_l<=L. This is a stronger sufficient local exclusion test, not a new full-range coverage claim.

## 3. Constant ratios and independent evaluations

If all coefficient ratios are constant across positions, the relation is a global matrix dependence because the first factors span X. After independent rescaling (on the enlarged incidence only), normalize to sum F_i=0. Eliminate F_j, fix m-2 matrices and prescribe F_i on the j-owner rows and columns. If the homogeneous freedom after both sets of owner constraints is bounded by B_ij, the relative dimension is at most

sum_{l in I excluding i,j}(N+d_l)+B_ij-1-(m-1)N
= sum_{l in I excluding i,j}d_l+B_ij-N-1.

In DEEP_CLUSTER the frozen B_ij bound is max(0,N+E-f(2s)+1)<=N-L-h-1, implying negativity. No separate m-1 coefficient cost is needed after normalization. For independent evaluations retain the exceptional sum: assuming its rank L on participating matrices (at least two), the dimension bound is sum d_i-L-1<=-1. The singleton case uses the separate t=s+1 mark exclusion.

## 4. Scope of geometric inputs and scalar estimates

Given the fixed-space dimensions N+d_i and N+d_i-(L-2s) of DEEP_CLUSTER section 3, restriction to exceptional arms has rank L-2s and image equal to the two own-mark annihilators inside the L-dimensional exceptional space. Two distinct owner images span it by genericity modulo the exceptional mark and 2s<=a-1<=b-1. This proves the claimed rank from those input dimensions, not the normalized paired-centre construction itself.

For the scalar estimates set W=s(s-1)>=90, s>=10, a>=2s+1, W<=Y<=L/2, h=floor(L/Y)>=2, b>=Y, L<=2b. For z=Y/W>=1, (5z-2)h-5-z>=0, so (2h+5+Y/W)s<=5L/(s-1). The frozen exterior count N>=r-(2h+5+Y/W)s-6 and r>ab/3 give N>ab/3-10b/(s-1)-6. This exceeds L+2ah+b, since h<=2b/W and a(1/3-4/W)>=21(1/3-4/90)>3+10/9+6/90. Hence N>4a-6 as well. For f(k)=k(L-k+1), f(2s)-E-L-h-2=(s-1)L-4s^2+2s-Y-h-2 >= (s-2)L-4s^2+2s-2 >0, using Y+h<=L, L>=2W, s>=10. These estimates are universal given the frozen count and hypotheses.

For NEGATIVE_BEYOND section 5 and PARITY_FREE_PEELING section 5 the weighted intersection lemma applies to homogeneous differences of two lift matrices with common F fixed. DO NOT subtract independent projective scales of the coupled lifts there: G_j-d_h F on the private marks couples their scales. The stronger projective count above is for the DEEP_CLUSTER enlarged dependent stratum.

## 5. Exact regression code and scope

The following Python source was run locally over F_1009 (exact modular elimination). It tests the weighted lemma, selected row injectivity and scalar bounds. This is regression evidence, not the proof of the characteristic-zero results above. The run gave 2049 weighted tests (1316 repeated, 371 distinct, 362 forced word), 1685 selected-row tests, 3551 scalar checks, all passing. Observed intersection dimensions: {0:1113,1:572,2:161,3:63,4:49,5:36,6:25,7:16,8:9,9:4,10:1}. No new auxiliary catalog replay (previously 1547/4304). Remaining: independent reconstruction of normalized paired-centre and padded rectangle ranks, packing and shared-star counts, and other downstream dependencies. No H2 or Lean changes, no official submission.

```python
import numpy as np
from itertools import combinations_with_replacement
P=1009
rng=np.random.default_rng(2026121621)

def rank(A):
    A=np.asarray(A,dtype=np.int64).copy()%P
    m,n=A.shape;r=0
    for j in range(n):
        k=np.flatnonzero(A[r:,j])
        if not len(k):continue
        k=int(k[0])+r;A[[r,k]]=A[[k,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
        A[r+1:]=(A[r+1:]-A[r+1:,j,None]*A[r])%P
        r+=1
        if r==m:break
    return r

counts={};dims={};selected_count=0
for a in range(4,11):
    N=max(a*(a+1)//2,4*a-6)
    pairs=list(combinations_with_replacement(range(a),2))
    while True:
        X=rng.integers(P,size=(N,a),dtype=np.int64)
        if rank(np.column_stack([X[:,i]*X[:,j]%P for i,j in pairs]))==len(pairs):break
    for g in range(1,a+1):
        for h in range(1,a+1):
            A=X[:,:g];B=X[:,a-h:];D=X[:,max(0,a-h):g] if g>a-h else X[:,:0]
            d=D.shape[1]
            assert rank(A)==g and rank(B)==h and rank(D)==d
            cases=[]
            for t in sorted(set([0,1,max(0,d-2),max(0,d-1),d,min(N,d+1)])):
                lam=np.ones(N,dtype=np.int64)
                lam[:t]=np.arange(2,t+2)
                cases.append(('repeated',lam))
            cases.append(('distinct',np.arange(1,N+1,dtype=np.int64)))
            for _ in range(200):
                F=A@rng.integers(P,size=g,dtype=np.int64)%P
                G=B@rng.integers(P,size=h,dtype=np.int64)%P
                if np.all(F) and np.all(G):
                    lam=np.array([int(y)*pow(int(x),-1,P)%P for x,y in zip(F,G)])
                    cases.append(('forced_word',lam));break
            for kind,lam in cases:
                q=g+h-rank(np.column_stack((A*lam[:,None]%P,B)))
                lower=max(d-rank(D[lam!=u]) for u in np.unique(lam))
                assert lower<=q<=max(1,lower),(a,g,h,kind,q,lower)
                if lower>=2:assert q==lower
                if kind=='forced_word':assert q>=1
                if kind=='distinct':assert q<=1
                counts[kind]=counts.get(kind,0)+1;dims[q]=dims.get(q,0)+1
                if q<=1:
                    mat=np.column_stack((A*lam[:,None]%P,B))
                    for trial in range(40):
                        selected=[]
                        for i in rng.permutation(N):
                            if rank(mat[selected+[int(i)]])>len(selected):selected.append(int(i))
                            if len(selected)==g+h-1:break
                        if len(selected)==g+h-1 and rank(A[selected])==g and rank(B[selected])==h:break
                    else:raise AssertionError(('no suitable row set',a,g,h,kind))
                    selected_count+=1
print('weighted intersection exact regressions:',counts,'total',sum(counts.values()))
print('observed intersection dimensions:',dict(sorted(dims.items())))
print('selected-row injectivity checks:',selected_count)
ct=0;min_margin=None
for s in range(10,81):
    W=s*(s-1)
    for a in [2*s+1,2*s+2,3*s,5*s,10*s]:
        for b in sorted(set([max(a,2*W-a+2),max(a,2*W-a+3),max(a,4*W),max(a,20*W)])):
            L=a+b-2
            for Y in sorted(set([W,W+1,L//3,L//2])):
                if not W<=Y<=L//2:continue
                h=L//Y
                assert (2*h+5)*s*W+Y*s <=5*L*s
                assert (s-1)*L-4*s*s+2*s-Y>=h+2
                margin=(a*b-3*(L+2*a*h+b+6))*W-3*((2*h+5)*W+Y)*s
                assert margin>0,(s,a,b,Y,margin)
                min_margin=margin if min_margin is None else min(min_margin,margin)
                ct+=1
print('DEEP_CLUSTER arithmetic regression:',ct,'cases; all positive')

```
