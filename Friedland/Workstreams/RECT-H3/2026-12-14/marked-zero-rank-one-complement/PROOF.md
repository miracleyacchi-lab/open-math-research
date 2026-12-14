# RECT-H3: exact marked-zero regime by decomposable orthogonal complements (2026-12-14)

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3, all 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)), D=2abc+1, actual common factors fixed before universal T. Partial mathematical proof, not official closure. Research start 6e897052d344a6f2f42d6727a773d98992dfc79b; predecessor bf5a3028f6a818205e18885ddd4544031f83f3fc (rank-bounded-interpolation). Comparison shows 10 intervening commits and no Friedland changes. Official parent page: R1.H1 proved, R1.H2 open. No H2 or official-repo changes.

## Exact theorem

For A,d>=2, B>=n, 0<=q=Ad-n<=A+d-2 (equivalently n>=(A-1)(d-1)+1 and n<=Ad), n full tangents in A x B x d together with t extra d-arms x' tensor y' tensor C^d span iff:
- q=0: t>=0;
- q>0: t>=max(B-n,ceil((B-n)q/d)).
No A>=d requirement. For A>=d the previous sharp high-overmark threshold was (d-1)(A+1); this lowers it by 2d-3.

## Lemma 1: decomposable complement of short rank-one span

Choose covectors u_i in X*, v_i in Z*, dimensions A,d, i=1..q, with every at most A of u_i and at most d of v_i independent. Put U=span(u_i tensor v_i), q<=A+d-2. The q forms are independent and U^perp is spanned by decomposable vectors.

For each partition I disjoint union J=[q], put X_I=intersection ker u_i, Z_J=intersection ker v_j. Define W_q=sum X_I tensor Z_J, contained in U^perp. Induct on q; q=0 immediate. In W_{q-1} keep admissible partitions of the first q-1 labels, |I|<=A-1, |J|<=d-1, with S_I=X_I tensor Z_J. On each S_I the restriction of l=u_q tensor v_q is nonzero by full spark. Its kernel in S_I is the sum (X_I intersect ker u_q) tensor Z_J + X_I tensor (Z_J intersect ker v_q), contained in W_q. Thus each S_I contributes at most one dimension modulo W_q. Adjacent partitions differing by moving one label have intersection containing X_{I union I'} tensor Z_{J union J'}, on which l remains nonzero by admissibility and full spark. Their one-dimensional quotient images therefore agree. The graph on admissible subsets is connected: the size interval is [max(0,q-1-(d-1)),min(q-1,A-1)]; it is a singleton at q=1, and otherwise has at least two consecutive sizes since q<=A+d-2 and A,d>=2. Exchanges via an adjacent size connect subsets of the same size, and additions/removals connect sizes. Thus dim(W_{q-1}/W_q)<=1. Nonzero l on W_{q-1} and W_q subset ker l force equality 1 and W_q=W_{q-1} intersect ker l. Induction gives independence, equality to U^perp, and decomposable spanning.

## Lemma 2: optimal shared interpolation of U

Write B'=B-n. A tuple of B' forms in U is sum_i (u_i tensor v_i) tensor w_i, w_i in C^{B'}*. If B'=0, trivial. For 0<q<=d take B' groups each containing every label. For q>d take the list 1,...,q repeated B' times; cut into consecutive groups of d, pad last group to d with distinct labels not already in it. There are t=max(B',ceil(B'q/d)) groups, and each label occurs in at least B' different groups. For a group S, choose x with u_i(x)=0 outside S and u_i(x)!=0 inside S. In the q>d case the outside has q-d<=A-2 labels; full spark ensures none of the inside covectors vanish identically on the outside annihilator. Avoid finitely many proper hyperplanes. In q<=d there is no outside. For each group use a shared extra arm with this x and B'-factor y. The v_i within S are independent, hence evaluation gives w_i(y)=0 for each i in S. Choose all t vectors y full spark in C^{B'} (Vandermonde). Each w_i vanishes on B' independent vectors and is zero. The evaluations use actual common factors, not independent fictitious coefficients.

## Proof of exact theorem

Normalize n independent B-mark factors to f_i, the first n coordinate vectors. In a dual tensor write each B-column as F_j in X* tensor Z*. The B-arm of mark i imposes F_j(x_i,z_i)=0 for all j. Generic common kernel has dimension q, since rank-one evaluations span the full dual. In marked columns j<=n, the other two arms additionally impose F_j(-,z_j)=F_j(x_j,-)=0. Before the other n-1 generic cuts the quotient has dimension (A-1)(d-1). Those independent generic rank-one cuts span its dual up to saturation: after fixing mark j the projections of other factors are independently arbitrary. Thus the marked residual dimension max(0,(A-1)(d-1)-(n-1)) is zero. This is a nonempty polynomial-open condition for each mark, hence all marks simultaneously.

By Lemma 1 choose n independent decomposable vectors spanning U^perp, and take these as the actual (x_i,z_i) marks. At this specialization the unmarked common kernel is U. Lemma 2 gives full annihilation of the unmarked columns using t actual arms supported on the unmarked B-coordinates. This gives a nonempty polynomial-open full-rank condition on the SAME parameter space of marks and extra arms. The marked-zero conditions are independently nonempty opens on this space; their intersection is nonempty over C, even if the rank-one complement specialization does not itself kill every marked column. For q=0 common cuts already suffice. All columns are zero.

Necessity: if a witness exists, openness makes it coexist with independent B-mark factors and generic marked/common-kernel dimensions. The unmarked B'q-dimensional space needs td>=B'q. If q>0 and t<B', the restricted extra B factors have a nonzero common annihilator w; tensoring w with any nonzero F in the common kernel gives a surviving dual tensor. Thus t>=B'. This proves the exact formula.

## Global application

For a permutation (A,B,C), split C=sum d_i, assign n_i full tangents to block i, sum n_i=r; each external point contributes an actual d_i-arm. Local full-rank witnesses give nonempty opens on the common factor parameter space; their intersection is nonempty. With sum n_i<r, assign spare points and promote arms to tangents without losing span. The nonzero full abc-minor has total degree <=2abc, so iterated univariate interpolation yields the exact integer grid {0,...,2abc}, retaining the quantifier order.

Examples: (5,8,17), r=25, axes (5,17,8), blocks (d,n)=(2,7),(3,9),(3,9); (5,8,20), r=26, axes (5,20,8), two (4,13) blocks; (6,6,15), r=22, axes (6,15,6), two (3,11) blocks. In (5,20,8) each 4-block has q=7, B'=7, exact t=13=r-n.

## Evidence and limits

Actual independent F_1009 checks: eight rank-one complement/shared-interpolation witnesses; eight literal local tangent-plus-extra-arm Jacobians at the exact bound and one fewer; global literal block-supported Jacobians for the three examples had full ranks 680,800,540. Local checks (A,B,d,n,t,rank,one-fewer rank):
(3,8,3,5,4,72,69), (4,11,3,7,7,132,130), (5,14,3,9,10,210,207), (3,13,5,9,5,195,191), (6,19,4,16,6,456,452), (4,16,5,13,5,320,319), (5,20,5,17,5,500,496), (6,20,3,16,4,360,358).
Arithmetic DP across all axis permutations, 4<=a<=b<=20 and strict c: 16320 formats; selected previous rules including rank-bounded-interpolation 5445; adding exact marked-zero rule 6157; +712, of which 620 have a>=5. These are comparisons of sufficient conditions, not an overall solved count or novelty against concurrent work. Full Python replay, exact modular logs and coverage code retained in the accompanying run package. The compact replay below independently checks the three global examples and the arithmetic counts; not a substitute for the symbolic proof.

~~~python
from collections import Counter
import numpy as np
P=1009
def rank(M):
    M=np.array(M,dtype=np.int64)%P
    i=0
    for j in range(M.shape[1]):
        if i==M.shape[0]: break
        p=np.flatnonzero(M[i:,j])
        if not len(p): continue
        k=i+int(p[0]); M[[i,k]]=M[[k,i]]
        M[i,j:]=M[i,j:]*pow(int(M[i,j]),-1,P)%P
        M[i+1:,j:]=(M[i+1:,j:]-M[i+1:,j,None]*M[i,j:])%P
        i+=1
    return i
rng=np.random.default_rng(20261214)
def global_jac(A,B,blocks):
    C=sum(d for d,n in blocks)
    EA,EB,EC=map(lambda k:np.eye(k,dtype=np.int64),(A,B,C))
    cols=[]; i=0
    def add(x,y,z): cols.append(np.einsum('i,j,k->ijk',x,y,z).ravel())
    for d,n in blocks:
        for _ in range(n):
            x=rng.integers(0,P,A,dtype=np.int64)
            y=rng.integers(0,P,B,dtype=np.int64)
            z=np.zeros(C,dtype=np.int64)
            z[i:i+d]=rng.integers(0,P,d,dtype=np.int64)
            for u in EA: add(u,y,z)
            for v in EB: add(x,v,z)
            for w in EC: add(x,y,w)
        i+=d
    return rank(np.array(cols).T)
for A,B,blocks in [(5,17,[(2,7),(3,9),(3,9)]),(5,20,[(4,13),(4,13)]),(6,15,[(3,11),(3,11)])]:
    C=sum(d for d,n in blocks); got=global_jac(A,B,blocks)
    assert got==A*B*C; print(A,B,C,blocks,got)

INF=10**9
def cd(x,y): return (x+y-1)//y
def costs(A,B,C,r):
    L=A+B-2; E=A*B-r
    n1=next((n for n in range(1,A+1) if n*(L+1-n)>=E),INF)
    old=[(1,n1)]; new=[(1,n1)]
    for d in range(2,C+1):
        n0=max(d,cd(d*E,L)); k,j=divmod(n0,d)
        n=n0 if d<=3 or j<=1 else (k+1)*d
        o=n if n<=A else INF
        for n in range(max(A+1,n0),min(B,r,A*d,o-1)+1):
            m=1
            while m<min(A,d) and m*(A+d-m)<=n: m+=1
            q=A*d-n; p=max(0,q-A-d+2)
            t=cd((B-n)*(max(q,m) if q else 0)+n*(max(p,m) if p else 0),m)
            if n+t<=r: o=n; break
        v=o
        for n in range(max(n0,A+1,A*d-A-d+2),min(B,r,A*d,o-1)+1):
            q=A*d-n; t=0 if q==0 else max(B-n,cd((B-n)*q,d))
            if n+t<=r: v=n; break
        if o<INF: old.append((d,o))
        if v<INF: new.append((d,v))
    return old,new
def dp(cost,C):
    a=[0]+[INF]*C
    for j in range(1,C+1): a[j]=min((a[j-d]+v for d,v in cost if d<=j),default=INF)
    return a[C]
cnt=Counter()
for a in range(4,21):
    for b in range(a,21):
        for c in range(b+1,(a-1)*(b-1)):
            r=cd(a*b*c,a+b+c-2); o=v=INF
            for A,B,C in [(a,b,c),(a,c,b),(b,c,a)]:
                old,new=costs(A,B,C,r); o=min(o,dp(old,C)); v=min(v,dp(new,C))
            cnt['total']+=1; cnt['old']+=o<=r; cnt['new']+=v<=r
            if v<=r<o:
                cnt['added']+=1; cnt['added_a5']+=a>=5
print(dict(cnt))
assert dict(cnt)==dict(total=16320,old=5445,new=6157,added=712,added_a5=620)
~~~

Remaining q>A+d-2 (nonzero marked columns) and arbitrary-c H3 open. No Lean, checker, official submission, or priority claim. Storage guard rules checked for this small new text path only; no whole-repo staged guard.

References: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 ; previous package rank-bounded-interpolation at bf5a3028f6a818205e18885ddd4544031f83f3fc.
