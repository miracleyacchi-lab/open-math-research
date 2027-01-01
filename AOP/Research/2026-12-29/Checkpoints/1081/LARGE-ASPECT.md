# Arbitrary B/A aspect extension of cyclic Fourier actual normal-span theorem

2027-01-01. Independent addendum candidate. Immutable base source AOP-CyclicFourier-ActualNormalSpan-Gale-NearUnbalancedOrdinary-Artifact-20270101.md SHA256 0e77f06618f988a0b24656260c12af6b2b80687bd2a9ee936d086d08b8866daa, 30728 bytes. The actual last-factor Gale and adjacent-critical consumers there are used unchanged (§§6–7), not assumed generalized. THIS addendum supplies the missing physical normal-span theorem for B≥2A−2 by a placement change in the actual Fourier core and a simpler determinant on genuine factor modes. No Lean, no claim beyond stated ordinary region. 

## Theorem

For integers A≥4 and B≥2A−2, G=A+B−2, H=G+1, r=(A−1)(B−1), the generic projected actual core normals at r pure A×B marks span H, in fact every H-subset independent (generic label permutation). Therefore at owner count r, any positive C ordinary tangent rank is expected; and for every third vector dimension C in [floor(rG/H),r], EVERY ordinary secant/tangent rank is expected by base §§6–7. Combining with base A≥4,max(A,6)≤B≤2A−2 gives the same all-ranks interval now for arbitrary B≥max(A,6). Only small A4 B4,5 and A5 B5 outside that union; no new claim there (may be covered by earlier research). This is unbounded aspect ratio and minimum dimension, without enumerating widths. It does not cover C far below near-unbalanced interval nor arbitrary marked/all-factor AOP.

## 1. Same genuine cyclic core, distant second short gap

Set d=A−1≥3, t=floor(B/2) (here use letter t for the index of second short gap! owner index below denoted s), r=d(B−1). Since B≥2d≥6, t≥d≥3 and t≤B−2. Let actual B exponent gaps g_0=1,g_t=d−1, all other g_j=d, sum r. Their two short positions are nonadjacent in cyclic order. Partial sums

    b_0=0,
    b_j=(j−1)d+1 for 1≤j≤t,
    b_j=(j−1)d for t+1≤j≤B−1.

Use same actual roots-of-unity pure marks x_s=(ζ^{s a})_{a=0..d}, y_s=(ζ^{s b_j}) over C, s∈Z/r. Every residue covered once/twice by length d+1 intervals, because consecutive gaps sum≥d+1; representative cell from latest starting interval [b_j,b_{j+1}−1], double earlier coefficient corresponds to edge j. Exactly H double residues. Thus literal pure radial span rank r, W dim H, and actual analytic dual chart by earlier coefficient unchanged from base §1. 

Center conormal equation unchanged except replace old gap index2 by t. Column totals equal c, weighted row sum r c=0 ⇒ c=0. Unique kernel line: gap0 coordinates x_i=0 except x_1=−1,x_d=+1; gap t variables y0=1,y1=−1; every other edge V_j=0. Thus actual projected owner width G and genuine normal support S={1,d,td,td+1}. Center F0 cells nonzero:

    (1,0,-1), (0,1,+1),
    (d,0,+1), (d-1,1,-1),
    (d-1,t,+1), (0,t+1,-1),
    (d,t,-1), (1,t+1,+1).

All eight distinct. At each owner index s conormal scales by ζ^{−sL}; true rank remains on small actual perturbations, normalize support entry as base. Missing H−4 rows: middle M=i=2..d−1 (d−2), left-large L_j=j d+1, j=1..t−1 (t−1), right-large R_j=j d mod r, j=t+1..B−1 (B−1−t, including wrap0). Their total d+B−4. Every displayed row distinct and outside S. 

## 2. Genuine modes, exact Fourier derivative and arc flows

Use only two literal actual factor modes:
- move y_s[t] multiplicatively by 1+ε Σ a_k ζ^{sk};
- move x_s[1] multiplicatively by 1+ε Σ c_k ζ^{sk}.
All other actual coordinates fixed. Same actual radial/tangent differentiated equations as base §3 with owner s replacing its t, so in normal dual chart row residue L and Fourier column f the derivative coefficient for a mode k appears only if k=L−f mod r, and equals earlier-cell differential at owner0. (The proof is literally the covariance identity dF_s[a,j]=ζ^{−s(L−k)}dF_0[a,j], using actual shifted radial characters and actual tangent row/column equations, with common normalization.)
 
For arc notation representative row a(p),column c(p), I_{p,q} indicator of crossed boundaries in prescribed forward circular arc, weighted sum = forward length − (a(q)−a(p)). As in base §4 column totals V_j uniquely solve residual b_col differences and weighted row sum Σ_i L_i (adjacent row coordinates). Middle coefficient exact formula x_i=L_i−Σ_large V_j−V_t for 2≤i≤d−1. 

For a_k (move y_t): p=td+k,q=p+1. Actual R_p=−1,R_q=+1 from two actual F0 entries, row target e_d−e_{d−1}, col0; after rep assignment b_row=e_d−e_{d−1}+e_{a(p)}−e_{a(q)}, b_col=e_{c(p)}−e_{c(q)}. Hence V=I_{p,q}, exact by weighted sum. In particular large-edge coefficient can be nonzero on a row L only at f=td+1, a center support frequency. All a modes vanish in large rows at unused frequencies. Further, if p=b_j+i−1,q=p+1 in same regular interval (g_j=d), with 2≤i≤d−1, then V=0 and L_m=1_{m=d}−1_{m=i}. Consequently among missing rows this derivative has ONLY x_i=−1, independent of normalization, no other missing coordinates.

For c_k (move x_1): p=1+k,q=td+1+k, forward length td (<r). Actual R_p=+1,R_q=−1. Initial col e_0−e_{t+1}, row0. Residual b_row=e_{a(q)}−e_{a(p)}, b_col=e_0−e_{t+1}−e_{c(p)}+e_{c(q)}. Thus V=I_{0,td}−I_{p,q} by column equations and weighted row sum a(q)−a(p). The original arc crosses edges0,..,t. For Fourier frequency f in 0..r−1 the shifted arc crosses row's boundary exactly if 2≤f≤td+1. Therefore the earlier derivative coefficient on a left-large row is

    +1 if f outside [2,td+1], otherwise 0,

and on a right-large row

    −1 if f inside [2,td+1], otherwise 0.

This includes wrap0 and all endpoints (arc left endpoint excluded, right included). These are genuine literal row/col equations, not independently assignable normal entries.

## 3. Exact large-row block using just two genuine modes

Select for each left row index j=1..t−1 frequency

    f_L(j)=(t+j−1)d+2

and for each right row j=t+1..B−1 frequency

    f_R(j)=(j−t−1)d+2.

All f_L lie strictly outside [2,td+1], below r: minimum td+2, max (2t−2)d+2<r for B=2t or 2t+1 (d≥3). All f_R between2 and td+1: maximum (B−t−2)d+2 ≤(t−1)d+2 ≤td+1. Both sets consistent mod d=2, so disjoint from S (residues0/1 mod d, d≥3), each has distinct entries and the two sets disjoint. 

Choose only two c amplitudes, fixed shifts mod r

    k_L=−(t−1)d−1,
    k_R=(t+1)d−2.

For left row L_j minus its own chosen f_L equals k_L, and right R_j minus f_R equals k_R. Within respective blocks, shift k_L appears only on left diagonal (because row spacing d, indices range <B−1), similarly k_R only right diagonal. More strongly k_L≡−1 mod d,k_R≡−2 mod d distinct, so k_R cannot appear within left block (row≡1,f≡2) nor k_L within right block (row≡0,f≡2). Cross left/right coefficients zero by frequency arc ranges regardless shifts. Thus with these two c modes, actual derivative submatrix of ALL B−2 large rows against chosen large columns is diagonal with entries +c_{k_L} (left), −c_{k_R} (right). Nonzero both. No a modes alter this block since their coefficients zero at all unused frequencies. 

## 4. Exact middle rows from independent actual y_t modes

Choose d−2 distinct regular right intervals j=t+2,...,t+d−1. They exist because B−t≥d for B≥2d; j≤B−1. For each such j choose frequency

    f_j = td+1−b_j mod r
        = r−(j−1−t)d+1.

These d−2 distinct unused frequencies have residue1 mod d, so disjoint all large columns (residue2), and are not center support: f_j>td+1 because j−1−t≤d−2≤B−t−2. Also f_j<r and >0. Match each middle row i=2..d−1 bijectively to one of these j. Choose a-mode shift k_i=i−f_j mod r. Then the actual shifted residues p=td+k_i=b_j+i−1, q=b_j+i lie inside same regular interval j (i≤d−1). From §2, its derivative among ALL missing rows has only value −1 at row i (others zero); its Fourier frequency at that row fixed f_j. Thus each a_{k_i} appears ONLY at its designated middle entry in the entire missing-row/unused-column derivative submatrix. The shifts distinct because modulo d residues i−1 distinct (1..d−2). 

Choose c_{k_L},c_{k_R} nonzero, and treat selected a amplitudes independently. The determinant coefficient of product of all a_{k_i} forces these precise middle rows/columns; remaining large block has already nonzero diagonal determinant. Thus full missing-row derivative minor is nonzero polynomial on actual factor amplitudes, even if the c modes add other finite coefficients in middle rows or middle columns. Choose one actual common amplitude tuple making full determinant nonzero. 

As in base §5, Fourier transform owner index (invertible); choose columns S plus all unused chosen frequency columns. At ε0 support 4×4 diagonal nonzero, missing rows zero; divide missing rows by ε and take limit. The lower-right derivative minor above nonzero with upper-right zero, hence finite actual perturbation gives normal rank H on same r actual marks. No arbitrary row transfer or extrapolation. Unique projected owner normals and radial rank persist as nonempty actual opens. Then generic H subsets basis by permutation symmetry and the full literal Gale/adjacent arguments base §§6–7 give precisely the stated theorem, including nonperfect. 

## 5. Replay scope

Optional exact finite sanity below computes derivative from integer row/column and radial representative system independently of symbolic arc formulas. It tests the diagonal large block and singleton missing derivative property for selected modes, rank, then actual determinant modular witness for a finite grid. The proof above is algebraic for every parameter in range and is not inferred by extrapolation. 

```python
import random

P=1009
def rr(M):
    A=[[x%P for x in row] for row in M]
    n=len(A); m=len(A[0]); piv=[]; j=0
    for k in range(m):
        l=next((i for i in range(j,n) if A[i][k]),None)
        if l is None: continue
        A[j],A[l]=A[l],A[j]
        u=pow(A[j][k],-1,P)
        A[j]=[u*x%P for x in A[j]]
        for i in range(n):
            if i==j or A[i][k]==0: continue
            v=A[i][k]
            A[i]=[(x-v*y)%P for x,y in zip(A[i],A[j])]
        piv.append(k);j+=1
        if j==n: break
    return A,piv

def build(A,B):
    d=A-1;r=d*(B-1)
    t=B//2;gap=[d]*B;gap[0]=1;gap[t]=d-1
    b=[0]
    for g in gap[:-1]: b.append(b[-1]+g)
    reps=[None]*r
    oth={}
    cell=[[] for _ in range(r)]
    for a in range(A):
        for j in range(B):
            cell[(a+b[j])%r].append((a,j))
    for j in range(B):
        for a in range(gap[j]):
            l=(a+b[j])%r
            assert reps[l] is None
            reps[l]=(a,j)
    for l,c in enumerate(cell):
        assert 1<=len(c)<=2 and reps[l] in c
        if len(c)==2: oth[l]=next(x for x in c if x!=reps[l])
    D=sorted(oth);H=A+B-1
    assert len(D)==H
    M=[[0]*H for _ in range(A+B)]
    for j,l in enumerate(D):
        a,k=oth[l];u,v=reps[l]
        M[a][j]+=1;M[A+k][j]+=1
        M[u][j]-=1;M[A+v][j]-=1
    aug=[row+[int(i==j) for j in range(A+B)] for i,row in enumerate(M)]
    R,piv=rr(aug)
    pv=[k for k in piv if k<H]
    assert len(pv)==H-1
    free=next(j for j in range(H) if j not in pv)
    Fv=[0]*H;Fv[free]=1
    for i,j in enumerate(pv): Fv[j]=-R[i][free]%P
    factor=pow(Fv[D.index(t*d)],-1,P)
    Fv=[x*factor%P for x in Fv]
    support={1,d,t*d,t*d+1}
    assert {l for l,x in zip(D,Fv) if x}==support
    assert [Fv[D.index(l)] for l in (1,d,t*d,t*d+1)]==[P-1,1,1,P-1]
    F=[[0]*B for _ in range(A)]
    for l,x in zip(D,Fv):
        a,j=oth[l];u,v=reps[l];F[a][j]=x;F[u][v]=-x%P
    expected={(1,0):P-1,(0,1):1,(d,0):1,(d-1,1):P-1,
              (d-1,t):1,(0,t+1):P-1,(d,t):P-1,(1,t+1):1}
    assert {(a,j):F[a][j] for a in range(A) for j in range(B) if F[a][j]}==expected
    def solve(mode,k):
        row=[0]*(A+B);rhs=[0]*r
        if mode in ('a','b'):
            j=t if mode=='a' else 0
            for a in range(A):
                z=-F[a][j];row[a]+=z;rhs[(a+b[j]+k)%r]+=z
        else:
            a=1
            for j in range(B):
                z=-F[a][j];row[A+j]+=z;rhs[(a+b[j]+k)%r]+=z
        for l,z in enumerate(rhs):
            a,j=reps[l];row[a]-=z;row[A+j]-=z
        # Gauge earlier free coordinate to zero; all missing derivative values gauge independent.
        v=[0]*H
        for i,j in enumerate(pv):
            v[j]=sum(R[i][H+t]*row[t] for t in range(A+B))%P
        assert all((sum(x*y for x,y in zip(M[i],v))-row[i])%P==0 for i in range(A+B))
        return dict(zip(D,v))
    return d,r,D,support,solve

def check(A,B):
    d,r,D,S,solve=build(A,B)
    t=B//2
    M=list(range(2,d))
    L=[j*d+1 for j in range(1,t)]
    R=[j*d%r for j in range(t+1,B)]
    fm=[(t*d+1-(j-1)*d)%r for j in range(t+2,t+d)]
    fl=[(t+j-1)*d+2 for j in range(1,t)]
    fr=[(j-t-1)*d+2 for j in range(t+1,B)]
    rows=M+L+R;cols=fm+fl+fr
    assert len(rows)==len(cols)==len(D)-4
    assert set(rows)==set(D)-S and not set(cols)&S and len(set(cols))==len(cols)
    kL=(-(t-1)*d-1)%r;kR=((t+1)*d-2)%r
    allm=[(i-f)%r for i,f in zip(M,fm)]
    assert len(set(allm))==len(M)
    dc={k:solve('c',k) for k in (kL,kR)}
    da={k:solve('a',k) for k in allm}
    # Check each literal a-mode's entire missing coefficient support, not an arbitrary row.
    for i,f,k in zip(M,fm,allm):
        assert {l:da[k][l] for l in rows if da[k][l]}=={i:P-1}
        assert (i-k)%r==f
    # Same two actual c modes give exact large block diagonal.
    for i,l in enumerate(L+R):
        for j,f in enumerate(fl+fr):
            k=(l-f)%r
            got=dc[k][l] if k in dc else 0
            assert got==(0 if i!=j else (1 if i<len(L) else P-1))
    # All chosen amplitude values 1 give actual derivative matrix rank;
    # a modes only middle diagonal, c modes may add other middle entries,
    # so use a polynomial specialization with common scalars.
    ok=False
    for amplitude in range(1,21):
        mat=[]
        for l in rows:
            row=[]
            for f in cols:
                k=(l-f)%r
                row.append(((amplitude*da[k][l] if k in da else 0)+(dc[k][l] if k in dc else 0))%P)
            mat.append(row)
        _,piv=rr(mat)
        if len(piv)==len(rows): ok=True;break
    assert ok
    print("PASS",A,B,"r",r,"normal_dim",len(D),"derivative_rank",len(piv),"a_amplitude",amplitude)

for A in range(4,10):
    d=A-1
    for B in (2*d,2*d+1,2*d+4,3*d+1,4*d+2):
        check(A,B)
print("PASS all 30 exact symbolic sanity cases")
```

Actual exit 0 (30 check invocations, 29 distinct formats; A4,B10 appears twice in this replay grid):
```
PASS 4 6 r 15 normal_dim 9 derivative_rank 5 a_amplitude 1
PASS 4 7 r 18 normal_dim 10 derivative_rank 6 a_amplitude 1
PASS 4 10 r 27 normal_dim 13 derivative_rank 9 a_amplitude 1
PASS 4 10 r 27 normal_dim 13 derivative_rank 9 a_amplitude 1
PASS 4 14 r 39 normal_dim 17 derivative_rank 13 a_amplitude 1
PASS 5 8 r 28 normal_dim 12 derivative_rank 8 a_amplitude 1
PASS 5 9 r 32 normal_dim 13 derivative_rank 9 a_amplitude 1
PASS 5 12 r 44 normal_dim 16 derivative_rank 12 a_amplitude 1
PASS 5 13 r 48 normal_dim 17 derivative_rank 13 a_amplitude 1
PASS 5 18 r 68 normal_dim 22 derivative_rank 18 a_amplitude 1
PASS 6 10 r 45 normal_dim 15 derivative_rank 11 a_amplitude 1
PASS 6 11 r 50 normal_dim 16 derivative_rank 12 a_amplitude 1
PASS 6 14 r 65 normal_dim 19 derivative_rank 15 a_amplitude 1
PASS 6 16 r 75 normal_dim 21 derivative_rank 17 a_amplitude 1
PASS 6 22 r 105 normal_dim 27 derivative_rank 23 a_amplitude 1
PASS 7 12 r 66 normal_dim 18 derivative_rank 14 a_amplitude 1
PASS 7 13 r 72 normal_dim 19 derivative_rank 15 a_amplitude 1
PASS 7 16 r 90 normal_dim 22 derivative_rank 18 a_amplitude 1
PASS 7 19 r 108 normal_dim 25 derivative_rank 21 a_amplitude 1
PASS 7 26 r 150 normal_dim 32 derivative_rank 28 a_amplitude 1
PASS 8 14 r 91 normal_dim 21 derivative_rank 17 a_amplitude 1
PASS 8 15 r 98 normal_dim 22 derivative_rank 18 a_amplitude 1
PASS 8 18 r 119 normal_dim 25 derivative_rank 21 a_amplitude 1
PASS 8 22 r 147 normal_dim 29 derivative_rank 25 a_amplitude 1
PASS 8 30 r 203 normal_dim 37 derivative_rank 33 a_amplitude 1
PASS 9 16 r 120 normal_dim 24 derivative_rank 20 a_amplitude 1
PASS 9 17 r 128 normal_dim 25 derivative_rank 21 a_amplitude 1
PASS 9 20 r 152 normal_dim 28 derivative_rank 24 a_amplitude 1
PASS 9 25 r 192 normal_dim 33 derivative_rank 29 a_amplitude 1
PASS 9 34 r 264 normal_dim 42 derivative_rank 38 a_amplitude 1
PASS all 30 exact symbolic sanity cases
```
