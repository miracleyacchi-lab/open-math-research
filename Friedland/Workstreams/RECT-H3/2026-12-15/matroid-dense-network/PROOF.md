# RECT-H3: matroidal strip interpolation and dense donor networks

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. All 4<=a<=b<c<(a-1)*(b-1), r=ceil(abc/(a+b+c-2)), grid size 2abc+1, fixed factors before universal T. PARTIAL result, not a proof of H3. Predecessor 7f4fcb96184e3ff44d370aa00ba2ec9155329152. Main comparison: one commit and four added Erdos1052 paths, no Friedland changes in returned diff. Official target and R1.H2 checked, R1.H1 proved, R1.H2 open; PR 186426 merged Dec 11 per public report; fixed merge 2bebd586f54a0a8c17f33664078a15ab4026038f from prior audit. No H2 changes.

## 1. Exact strip theorem for arbitrary hyperplane arrangements

Let H=C^h, h>=2, lambda_i (1<=i<=K) be arbitrary nonzero functionals, possibly proportional or nonspanning. F_i:C^s -> ker lambda_i, s>=1. One genuine shared evaluation is sum_i y_i F_i(v)=0. Write r(J)=dim span(lambda_i:i in J), and rho=min_{J:r(J)<h}(K-|J|)/(h-r(J)). The exact minimum is

    t_min=s*K-floor(s*rho).

For b=s*K-t, 0<=b<=s*K, b<=s+K-2 or min(s,K)=1, the exact generic residual dimension is

    max(0,max_J(b*(h-r(J))-s*(K-|J|))).

Lower bound: restrict all F_i to the output H_J=ann(span lambda_J), of dimension h-r(J). The dimension before evaluations is at least s*(K*(h-r(J))-(K-|J|)), and each evaluation imposes at most h-r(J) equations. This proves both lower bounds, including outside the window.

Upper bound in the window: give each of the K matroid labels s parallel copies. Edmonds' matroid union rank theorem says the largest union of b independent groups has size M_b=min_J(s*(K-|J|)+b*r(J)); in the union formula one may include all parallel copies of any included label without increasing rank. For b=0 trivial. Otherwise M_b>=b since all labels are nonzero and b<=s*K; split groups to obtain b nonempty groups I_l. Choose v_l full spark in C^s and y_l the indicator of I_l. The b products v_l tensor y_l are independent, since at each coordinate at most s active v_l occur and each group is nonempty. Let their span be W. A vector sum_l v_l tensor y_l tensor w_l in W tensor H belongs to the strip iff lambda_i(w_l)=0 for all i in I_l, by the same coordinatewise independence. Each group is independent, hence intersection dimension b*h-M_b. This attains the lower bound and persists for generic b rank-one generators by the maximal-minor open condition.

Rank-one complement lemma: the common kernel of b<=s+K-2 generic decomposable covectors in C^s tensor C^K is spanned by decomposable vectors. When one factor has dimension one this holds for any b. Otherwise split b labels between the factors, take products of their hyperplane intersections, and induct. For b-1 labels nonzero products are indexed by splits I of sizes in [max(0,b-K),min(b-1,s-1)]. The interval has at least two consecutive sizes if b-1>0; their graph under adding/deleting a label is connected (exchanges by add-delete or delete-add). Adjacent old products intersect in a nonzero product on which the next generic covector is nonzero. The kernel of that covector on each old product is the sum of the two new products assigning the label to either factor. Thus modulo the sum of new products the one-dimensional images of all old products coincide along the graph; the span loses exactly one dimension, equal to the drop of the full common kernel. Base b=0 is the full tensor product. This proves the lemma. Apply it to the annihilator of generic W above (coordinate pairings identify vectors/covectors). Choose its decomposable basis of t=s*K-b genuine evaluations. Their kernel is W tensor H. This proves the window formula.

For any s choose rho=u/v in lowest terms, denominator v<=h (rho=0 has denominator 1). Split the source into v-dimensional summands and one remainder. For a summand of dimension s1<=h, b1=floor(s1*rho)<=K by J=empty; when s1>=2 and K>=2 this is <=s1+K-2, otherwise the one-dimensional lemma applies. The window construction gives zero residual on each summand; supports on the source summands separate the evaluations. Sum b1=floor(s*rho) since v*rho is integral. This proves the exact threshold for ALL s. It equals the raw dimension bound ceil(s*K*(h-1)/h) for all s iff rho=K/h iff r(J)>=h*|J|/K for every J. This is uniform density. No cyclic order is needed. Nonspanning lambda gives rho=0.

## 2. Dense networks, arbitrary donor/receiver ratio

Let D,R>=1, h=D+R, K=2D+R. Choose a D-by-R matrix V with every square minor nonzero (Cauchy). Use independent output functionals F_i and H_j for receivers and donors. Actual shared middle factors:

    lambda_Ri=F_i; lambda_Aj=H_j; lambda_Bj=H_j-sum_i V[j,i]*F_i.

They are pairwise nonproportional and span H*. They arise by perturbing one middle factor of each double donor (nonzero perturbation scale can be absorbed by receiver-coordinate rescaling). The relation matrix C has receiver columns V[:,i], donor columns -e_j,+e_j. For subset Q containing a distinct donor indices and b receiver labels, rank_C(Q)=min(D,a+b). When rank<D, |Q|<=2a+b<=2 rank_C(Q); when rank=D, |Q|<=K. Thus rank_C(Q)>=D*|Q|/K. The relation nullity identity gives r(J)=|J|-D+rank_C(complement J)>=h*|J|/K. By Section 1 the mixed strips have exact threshold ceil(s*K*(h-1)/h) for every D,R,s. This handles every positive rational ratio R/D, not just alternating paths.

## 3. General full-block sufficient bound (not optimal)

For A,d>=K, K<=n<=Ad, set E=Ad-n,L=A+d-2,s=A+d-2K. Normalize the K marked x,z to corresponding coordinate vectors. Conormal is an A-by-d H-valued array G with G_ii=0 at marks and lambda_i(G_ij)=0, lambda_j(G_ij)=0 on marked rows and columns. Pairwise nonproportionality gives dimension h*(Ad-K)-KL. Each other mark gives one genuine evaluation G(x,z)=0.

Kill the unmarked corner with (A-K)*(d-K) coordinate evaluations. For every marked row i use K-2 evaluations x=e_i, z supported on the K-1 other marked columns, with scalar kernel one-dimensional with all entries nonzero. Then G_ij=c_j*w, all c_j nonzero, and the row/column conditions imply w in every ker lambda_j, so w=0. This kills the core at cost K*(K-2). The remaining mixed strips are precisely the Section 2 strip with source s. Realize each shared evaluation by using y as both marked parts of x,z and the two portions of v as their unmarked parts. Corner and core are zero. Total sufficient cost t0=(A-K)*(d-K)+K*(K-2)+ceil(s*K*(h-1)/h). Thus n-K>=t0, equivalently E<=K+floor(s*K/h), guarantees full span. Necessary bound E<=floor(K*L/h) is generally stronger. Do NOT claim the stronger bound proved or universal H3 coverage.

## 4. Eliminate all fixed-output-subspace dimension obstructions

For any nonzero W<=H, w=dim W, let N be the number of lambda labels nonzero on W, g_i the sizes of their proportionality classes. Restricted conormal dimension before extra arms is exactly w*(Ad-K)-N*L+sum_i g_i*(g_i-1): each nonzero mark imposes L scalar conditions on off-diagonal entries, and two off-diagonal marked constraints coincide exactly for proportional restrictions. Each additional arm removes at most w, so necessary is w*E<=N*L-sum_i g_i*(g_i-1).

For dense network this inequality for every W follows from E<=K*L/h when A,d>=K. Identify H with ker C by the lambda evaluations. Any w-dimensional subspace supported on N labels has w<=N-rank_C(support), and rank_C(support)>=min(D,ceil(N/2)). Therefore N>=min(2w,w+D). Kill the common line of a proportionality group: dimension drops to w-1, support to exactly N-g_i. Hence N-g_i>=min(2(w-1),w-1+D).

Put alpha=K/h, beta=R/h=2-alpha, delta=N-alpha*w. We show sum g_i*(g_i-1)<=delta*L. If w>D, z=N-w-D>=0, g_i<=z+1, sum<=N*z, delta=z+D*(1-w/h)>=z, and L>=N. If w<=D, z=N-2w>=0, g_i<=z+2, sum<=N*(z+1), delta=z+beta*w. For z=0, L>=2K-2>=2h/R, giving delta*L>=2w=N. For z>=1 and N<K, L>=2N, giving delta*L>=2Nz>=N*(z+1). For N=K,z>=2, K>=4 and z*(2K-2)>=K*(z+1). Last case N=K,z=1 implies R=1,w=D, delta=1+D/(D+1), L>=4D, delta*L>=4D+2=2N. Thus all cases pass. This is an obstruction audit, NOT a proof of optimal core evaluation rank; variable output spaces may give additional obstructions.

## 5. H3 connection and remaining work

Choose any two tensor axes A,d, block the remaining axis into h-sized blocks, with K supported marks per dense block and n=r total marks. Other marks give exactly n-K genuine arms in each block. If the sufficient condition in Section 3 holds in every block, simultaneous full span follows from the intersection of nonempty minor opens on the same irreducible block-supported parameter space. A nonzero abc-minor of the literal Jacobian has total degree <=2abc; multivariable root counting gives a nonzero value on {0,...,2abc} per factor coordinate, exactly the official grid and quantifier order. No claim of new full H3 formats or general expected-rank coverage. The remaining central issue is optimal dense-network core rank at E<=K*L/h, beyond the elementary bound; also K<=min(A,d), all global ratios and residues. No Lean, official checker/submission, independent human review, full H2 audit, or whole-repository storage guard. Novelty not established.

## 6. Reproducible regression code (finite tests only)

Executed the following exact F_1009 code in this run. All 32 strip thresholds passed; all 32 at one fewer evaluation were deficient. All 28 additional window cases matched exact predicted corank. All 18 normalized three-arm dense conormal checks passed (nine D,R pairs, elementary and dimension thresholds; first seed in every core case). The stronger threshold is only numerically supported here, not proved. The Cauchy matrices have nonzero minors modulo 1009 and hence the integer representatives have nonzero minors over C. For the dense core, pairwise independence makes cell constraint ranks agree over C and F_1009; a full modular combined rank is a valid characteristic-zero witness for that individual case.

```python
import numpy as np
from fractions import Fraction
from itertools import combinations
P=1009
rng=np.random.default_rng(202612150741)
def rref(M):
    a=np.array(M,dtype=np.int64,copy=True)%P
    m,n=a.shape; piv=[]; r=0
    for j in range(n):
        ids=np.flatnonzero(a[r:,j])
        if not len(ids):continue
        k=r+ids[0]; a[[r,k]]=a[[k,r]]
        a[r]=a[r]*pow(int(a[r,j]),-1,P)%P
        ix=np.flatnonzero(a[:,j]); ix=ix[ix!=r]
        if len(ix):a[ix]=(a[ix]-a[ix,j,None]*a[r])%P
        piv.append(j);r+=1
        if r==m:break
    return a,piv
def rank(M):return len(rref(M)[1])
def null(M,h):
    a,piv=rref(np.array(M,dtype=np.int64).reshape(-1,h));out=[]
    for j in range(h):
        if j in piv:continue
        x=np.zeros(h,dtype=np.int64);x[j]=1
        for i,k in enumerate(piv):x[k]=-a[i,j]%P
        out.append(x)
    return out
def profiles(lam):
    K,h=lam.shape
    return [(k,rank(lam[list(J)]) if J else 0) for k in range(K+1) for J in combinations(range(K),k)]
def dense(D,R):
    h=D+R;eye=np.eye(h,dtype=np.int64)
    V=np.array([[pow(2+j+D+i,-1,P) for i in range(R)] for j in range(D)],dtype=np.int64)
    rows=[eye[i].copy() for i in range(R)]
    for j in range(D):
        a=eye[R+j].copy();b=a.copy();b[:R]=-V[j];rows.extend([a,b])
    return np.array(rows)
def evalmat(X,Z,I,J,V):
    return ((X[:,I]*Z[:,J])[:,None,:]*V.T[None,:,:]).reshape(-1,len(I))%P
def matrix(A,d,lam,core):
    K,h=lam.shape;I=[];J=[];V=[]
    for i in range(A):
        for j in range(d):
            if core and i==j and i<K:continue
            rows=([lam[u] for u in (i,j) if u<K] if core else [lam[j]])
            for w in null(rows,h):I.append(i);J.append(j);V.append(w)
    return np.array(I),np.array(J),np.array(V)
def strip(lam,s,prof):
    K,h=lam.shape;rho=min(Fraction(K-k,h-r) for k,r in prof if r<h)
    bmax=(s*rho.numerator)//rho.denominator;t=s*K-bmax
    I,J,V=matrix(s,K,lam,False);dim=len(I)
    for attempt in range(5):
        X=rng.integers(0,P,(t,s),dtype=np.int64);Z=rng.integers(0,P,(t,K),dtype=np.int64)
        M=evalmat(X,Z,I,J,V);full=rank(M);prev=rank(M[:max(0,t-1)*h])
        if full==dim and prev<dim:break
    assert full==dim and prev<dim,(s,t,full,dim,prev)
    print('strip',K,h,'s',s,'rho',str(rho),'t',t,'ranks',prev,full,'/',dim,flush=True)
    b=min(s*K,s+K-2,bmax+1)
    if b>bmax:
        T=s*K-b;pred=max(0,max(b*(h-r)-s*(K-k) for k,r in prof))
        for _ in range(5):
            xx=rng.integers(0,P,(T,s),dtype=np.int64);zz=rng.integers(0,P,(T,K),dtype=np.int64)
            rr=rank(evalmat(xx,zz,I,J,V)) if T else 0
            if dim-rr==pred:break
        assert dim-rr==pred,(b,pred,dim-rr)
        print('window','b',b,'corank',dim-rr,flush=True)
        return 1
    return 0
def core_test(D,R,A,d,E):
    lam=dense(D,R);K,h=lam.shape;n=A*d-E;t=n-K
    assert A>=K and d>=K and t>=0
    I,J,V=matrix(A,d,lam,True);dim=len(I)
    for attempt in range(3):
        X=rng.integers(0,P,(t,A),dtype=np.int64);Z=rng.integers(0,P,(t,d),dtype=np.int64)
        rr=rank(evalmat(X,Z,I,J,V));expected=max(0,h*E-K*(A+d-2))
        if dim-rr==expected:break
    print('core',D,R,A,d,E,'corank',dim-rr,'expected',expected,'attempt',attempt,flush=True)
    return dim-rr==expected
if __name__=='__main__':
    cases=[np.array([[1,0],[1,0],[0,1]]),np.array([[1,0,0],[1,0,0],[1,0,0],[0,1,0],[0,0,1]]),np.array([[1,0,0],[0,1,0],[1,1,0]]),np.array([[1,0,0],[0,1,0],[0,0,1],[1,1,1],[1,2,3]]),dense(1,1),dense(2,3),dense(3,2),dense(2,5)]
    windows=0
    for lam in cases:
        pr=profiles(lam)
        for s in (1,2,4,7):windows+=strip(lam,s,pr)
    good=0;num=0
    for D,R in [(1,1),(1,3),(2,1),(2,3),(3,2),(2,5),(3,4),(4,1),(3,5)]:
        K=2*D+R;h=D+R;A=K;d=K+1
        for E in (K+(A+d-2*K)*K//h,(K*(A+d-2))//h):
            num+=1;good+=core_test(D,R,A,d,E)
    print('summary: 32 strip thresholds, windows',windows,'core maximal ranks',good,'/',num,flush=True)
```

Observed final line: summary: 32 strip thresholds, windows 28 core maximal ranks 18 / 18.

Sources: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://github.com/lefttosolve2/open-math-agents/pull/186426 ; https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 ; Edmonds matroid union theorem (Theorem 15.5) https://courses.physics.illinois.edu/cs586/sp2022/main.pdf .
