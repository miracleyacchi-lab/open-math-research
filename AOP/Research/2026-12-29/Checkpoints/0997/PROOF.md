# Odd minimum extension of the ordinary multiple-new commutator-pole / genuine cross Schur proof

Mathematical addendum to the immutable even-minimum multiple-new source AOP-OrdinaryEvenMinimumMultipleNewSchur-Artifact-20270101.md, SHA256 ac427db58ca48e75aaad835a485d28fb288af5c9927c6936bb35d68aa1b6183f. The new ingredient is a 5×5 singular commutator block of nullity2 at odd tight density; this avoids any need to pretend an odd dimension admits binary pair partition of the core A. Only B is grouped in binary pieces. The old exact common inverse, reserve, rank-one probe, tilt, and genuine secondary new-owner pair-cross Schur proof transfers with the explicit checks below; no further independent tangent-kernel claim is assumed. Conditional on mathematical acceptance of that base proof, this addendum proves the stated odd-minimum lower family. No upper critical claim, not Lean, no general AOP theorem.

## Theorem / exact scope

Let A odd≥4h+1 with h≥1, B=4N, C0=A+B−2, C=C0+1, r0=AB/2. Define s=A−2, Lsel=h(A+h−3), Rres=ceil((A−h)/(A−4h)). Assume N≥2 Lsel+h Rres and (r0+h)(2C0+1)≤AB C. Then actual generic ordinary tangents at r0+h points are independent, dimension (r0+h)(2C0+1), and all ranks below expected.

For every odd minimum A≥5, take h=floor(A/4). The ordinary floor is exactly r0+h whenever (A−4h)B≥h(4A−6): indeed AB C/(2C0+1)=r0+AB/[2(2B+2A−3)] with the last fraction less than A/4<h+1, and that integer inequality makes it ≥h. Thus true lower critical rank for every odd minimum A≥5 on an explicit infinite family B=4N sufficiently large. A=3 is not claimed by this source. Other B, other offsets C, and upper critical rank are outside scope. Together with base even-min proof, this gives a lower family for every integer minimum A≥5 (not full classification).

## 1. The only affected paired local commutator lemma

The even base uses each pair of old large-axis binary groups g,p (secondary alpha0, primary alpha1) with D_p=T diagonal distinct, D_g=T+γ E, actual old ordinary A factors eigenbases of those matrices. Choose zero-diagonal M0=[E,T]. In base h disjoint 4-blocks with subdivision 2+2, M0=[0 U;V 0] with U,V 2×2 rank1 all entries nonzero, and remaining even dims invertible 2-block commutators. On each singular 4-block, rank2, nullity2, M0 T on its kernel has rank2 and M0 D_g likewise small nonzero γ. Actual leading transfer images P_g/P_p dimension2. The true coker restrictions on X+D_p X and X+D_g X must have rank2h globally, where X span shared h new A vectors. These local rank counts alone are not enough: these are exactly the assumptions consumed for the pair pole formula [D_g,D_p²]k=γ M0 T k and reverse −γ M0 D_g k on K=ker M0. We now supply these properties for odd A with an explicit permitted enlargement.

Case A−4h≥3 odd: keep all h old 4-blocks unchanged. Put the remaining odd dimension in one block whose M0 is the cyclic derangement permutation (zero diagonal, full rank, all columns nonzero). Then E_{ij}=(M0)_{ij}/(T_j−T_i) for i≠j. This remainder adds no commutator kernel/coker. Perturb only h singular blocks as before. D_g regular semisimple for sufficiently small γ by T's distinct eigenvalues. Each E column has some nonzero offdiag entry even on the remainder, so D_g and D_p share no eigenvector. All pole rank and coker tests identical to base; pair parameter product irreducible.

Case A−4h=1: replace exactly one 4-block by a 5-block split 2+3, leaving h−1 ordinary 4-blocks. Here take

    M0 = [ 0 U ; V0 0 ],
    U: C^3→C^2 rank2,
    V0: C^2→C^3 rank1.

Choose U all entries nonzero and its kernel k_U all three coordinates nonzero (e.g. rows (1,1,1),(1,2,3)); choose V0=u v^T with all u∈C^3 and v∈C^2 coordinates nonzero. Both choices lie in irreducible parameter spaces with the stated open restrictions. M0 has rank3, kernel dim2 equal one line in small half ker V0 and one line in large half ker U. Its image is small full 2-space and large line <u>; coker is solely C^3/<u>. On the small kernel line k_V, v^T k_V=0 but v^T T_small k_V≠0 by distinct diagonal entries; hence M0 T k_V a nonzero vector in large line <u>. On large kernel line k_U, T_large k_U not proportional to k_U (all three coordinates nonzero, spectrum distinct), so U T_large k_U≠0, in the small half. These two images independent. Thus M0 T on the kernel rank2. Set E_{ij}=(M0)_{ij}/(T_j−T_i), i≠j, and diagonal zero. It has some offdiag nonzero in every column. D_g=T+γ E regular semisimple and M0 D_g|K rank2 for sufficiently small nonzero γ by continuity. Both output two-spaces, possibly different in the two directions, lie in im M0. This is all that the base proof needs; it never uses equality of the pair's two E_g spaces after this local lemma.

The coker input rank2 on the chosen x_j for this enlarged block is also actual. Choose x_j supported in two of the large-half coordinates with both nonzero; u has nonzero third coord, so x_j,T x_j give independent images in C^3/<u>. D_g x_j differs from T x_j by a vector in small half, killed by coker, hence same independence. For the other h−1 singular 4-blocks use old support choice. Together coker images of the h independent x_j and T x_j or D_g x_j have rank2h. In particular both actual L=X+D_{receiver}X dim2h and disjoint from respective leading images in im M0. Nonempty rank opens remain for generic shared X and independent pair conjugation, as base.

## 2. Actual simple-pole perturbation of 5-block with no arbitrary commutator entries

Need actual perturb D_g(ε)=D_g+ε K so [K,T]=N0 lifts full old coker by kernel. Any zero-diagonal N0 allowed because T distinct: choose K_ij=N0_ij/(T_j−T_i). Choose blockwise N0:
* cross block large←small sends k_V to vector with nonzero chosen class in C^3/<u>; arbitrary such output possible (cross all entries available).
* internal large→large offdiagonal sends k_U to any chosen vector whose class complements previous one; possible because each coordinate of k_U nonzero, choose one off-diagonal input per output row to prescribe its row value. Other components zero. It does not act on k_V.

Thus the true first variation from kernel 2-space to cokernel 2-space is invertible. Elementary elimination of a nonsingular rank3 pivot gives remaining 2×2 Schur block = ε times that invertible variation + O(ε²), so inverse has simple pole with leading rank2 isomorphism from coker to kernel. Reverse commutator negative same. All original M0 rows maintained exactly, no hypothetical perturbing only coefficient quadrants. As T diagonal distinct and every M0 column has offdiag nonzero, no common eigenvector at ε0 or nearby; every actual old owner external plane 2-dimensional. Pair basis choices exist generically via regular semisimple matrices. Remaining 4-blocks retain previous elementary rank-one 2×2 simple poles. Thus globally both pair commutator inverse leading maps have rank2h, both directional physical transfer images dimension2h, coker input rank2h on X/TX or X/D_gX. The exact same off-pair full-commutator rank opens obtained by independently rotating pairs apply. The 5-block uses U full matrix rank2 open, V full-support rank-one parametrization, plus all previous independent parameter factors, so actual full parameter product irreducible. For γ small nonzero witnesses, algebraic rank opens extend as in base. No step needs all x_j block-supported in the final tuple; this is only a witness of nonempty coker rank open.

## 3. Off-pair probe and all other exact base steps unaffected

For odd A use an odd A-cycle permutation (A≥5), full derangement, to choose [D_g,K]=Pperm in D_g eigenbasis. The actual off-pair v-direction formula (D_p+M D_p M^{-1})q still tends under D_p=Tdiag+δK to (Tdiag+Pperm Tdiag Pperm^{-1})q with independent arbitrary diagonal outputs, I+cycle permutation invertible over C because cycle odd. Each selected g has proper H_g of dim4h since A≥4h+1. Even in the tight case A−4h=1 its residual quotient nonzero and one rank-one probe per chosen group suffices: original shared/cross evaluation count h²+h(s−1)=Lsel uses ONE scalar row per selected group, not a claim needing dimension≥2. The actual pair GL preserving X setwise changes available row coordinates as before; each probe group independent.

Reserve proof only needs dimension 4h of H_g, containing X, so H_g/X 3h-space in A−h and positive codim A−4h. With repeated independently rotated reserve groups Rres per new A-arm parameter, their common intersection exactly X obtained by coordinate placement; possible even when codim1. True A/B core tangent sum h(A+B−h), individual true radial only, cross kernel K_new exactly h(h−1) at new last slot, all q_{jl} independent as previous. No parity assumption in these calculations; they use only X,D_g X independent, reserve and nonzero full-column t. X avoidance of old external planes still generic since h+2≤A. Old core quotient W_g≅A and own B-group eigenbasis argument likewise parity free; old last space C0=S plus m 2-spaces and s=A−2 Vandermonde marks works for every A. 

Therefore the base's complete SAME-tuple combined transfer proof applies, with just the corrected E_g per direction: private old V_g⊗P pole images onto each E_g, actual shared/cross S tilt into dedicated off-pair probes, rank-open joint matrix-unit evaluations of X-row and t-row, reserve removal of all A-arm terms, genuine σ old last movement, residual K_new literal pair-cross relations consumed by ρ new last motion w_j=ν_j s0. In no part does that argument use E_g=E_p inside a pair, only independent actual rank2h per target and L_g∩E_g=0, all now proved. The actual secondary Schur −σF((w_j−w_l)⊗q_{jl}) mod T+F(C0⊗P) remains the same exact map on genuine new raw relations. All labels physical in both motions. This completes odd lower theorem subject to base theorem acceptance, not only a local pole step.

## 4. Independent exact local replay and separate actual small odd tuple

The following exact rational 5-block script verifies rank3, two kernel directions, 2 ranks of both actual leading map formulas, actual coker rank2 on x, Tx and x,Dg x, full induced coker perturbation, and det(M+εN)=3 ε². It is not the proof of the generic family, but an explicit check of its new block with no GF semisimplicity inference.

```python
import sympy as S
T=S.diag(1,2,3,4,5)
U=S.Matrix([[1,1,1],[1,2,3]])
V=S.Matrix([[1,2],[2,4],[3,6]])
M=S.zeros(5);M[:2,2:]=U;M[2:,:2]=V
K=S.Matrix([[-2,0],[1,0],[0,1],[0,-2],[0,1]])
assert M*K==S.zeros(5,2) and M.rank()==3
E=S.zeros(5)
for i in range(5):
    for j in range(5):
        if i!=j: E[i,j]=M[i,j]/(T[j,j]-T[i,i])
assert E*T-T*E==M
Dg=T+E/11
assert (M*T*K).rank()==2 and (M*Dg*K).rank()==2
x=S.Matrix([0,0,1,1,0])
assert M.row_join(x).row_join(T*x).rank()==5
assert M.row_join(x).row_join(Dg*x).rank()==5
N=S.zeros(5); N[2,1]=1; N[3,2]=1
assert M.row_join(N*K).rank()==5
eps=S.symbols("eps")
det=S.expand((M+eps*N).det())
assert det.coeff(eps,0)==det.coeff(eps,1)==0 and det.coeff(eps,2)!=0
print("five-block rank",M.rank(),"kernel",K.cols,"both true leading maps", (M*T*K).rank(),(M*Dg*K).rank())
print("coker X,T X and X,Dg X rank increments 2,2 ; coker perturb rank increment 2")
print("det(M+eps*N) =",det)
print("PASS exact rational five-block")
```

Actual exit code 0:

```
five-block rank 3 kernel 2 both true leading maps 2 2
coker X,T X and X,Dg X rank increments 2,2 ; coker perturb rank increment 2
det(M+eps*N) = 3*eps**2
PASS exact rational five-block
```

The following separate exact GF1009 replay reconstructs an actual small odd ordinary lower tuple A5,B16,C20, h1, below the conservative N theorem gate. It uses actual regular eigenbasis labels and old last tilts, and confirms old J local ranks95 each, genuine new core tangent rank20, added actual source rank19, floor41 (ambient1600, raw1599). This is a distinct finite actual witness, not a claim GF verifies the characteristic-zero family.

```python
import numpy as np
P=1009
rng=np.random.default_rng(240103)
A,h,B=5,1,16; m=B//2; C0=A+B-2; S=A-2
def rr(M):
    X=np.array(M,dtype=np.int64,copy=True)%P
    n,m=X.shape; piv=[]; j=0
    for k in range(m):
        ids=np.flatnonzero(X[j:,k])
        if not len(ids): continue
        i=j+int(ids[0]); X[[i,j]]=X[[j,i]]
        X[j]=X[j]*pow(int(X[j,k]),-1,P)%P
        f=X[:,k].copy(); f[j]=0
        X=(X-f[:,None]*X[j][None,:])%P
        piv.append(k); j+=1
        if j==n: break
    return X,piv
def inv(M):
    n=len(M); X,p=rr(np.concatenate([M,np.eye(n,dtype=np.int64)],axis=1))
    assert p[:n]==list(range(n))
    return X[:,n:]
basis=[]; eig=[]; D=[]
for g in range(m):
    X=rng.integers(0,P,(A,A)); Xi=inv(X)
    t=rng.choice(np.arange(1,P),A,replace=False)
    basis.append(X); eig.append(t); D.append((X*t[None,:])@Xi%P)
Xnew=rng.integers(0,P,(A,h))
Tcoef=rng.integers(1,P,(m,h))
assert len(rr(Xnew)[1])==h and len(rr(Tcoef)[1])==h
I=np.eye(C0,dtype=np.int64)
Z=[]; lam=[]
for g in range(m):
    z=[]; l=[]
    L=rng.integers(0,P,(C0,S))
    L[:S]=0;L[S+2*g:S+2*g+2]=0
    for t in eig[g]:
        t=int(t); s=np.array([pow(t,j,P) for j in range(2,A)],dtype=np.int64)
        v=np.zeros(C0,dtype=np.int64);v[:S]=s
        v[S+2*g]=1;v[S+2*g+1]=t
        v=(v+L@s)%P
        z.append(v);l.append((g%2)*t*t%P)
    Z.append(z);lam.append(l)
F=[]; oldrank=[]
cross=[(j,l) for j in range(h) for l in range(h) if j!=l]
for g in range(m):
    J=[];Q=[]
    assert len(rr(np.concatenate([Xnew,D[g]@Xnew%P],axis=1))[1])==2*h
    for v in range(m):
        for i in range(A):
            if v==g:
                us=np.eye(A,dtype=np.int64).T
            else:
                u=basis[v][:,i];us=[u,D[g]@u%P]
                assert len(rr(np.concatenate([Xnew,np.array(us).T],axis=1))[1])==h+2
            for u in us:
                J.append(np.kron(Z[v][i],u)%P)
                Q.append(lam[v][i]*u%P)
    J=np.array(J,dtype=np.int64).T;Q=np.array(Q,dtype=np.int64).T
    rhs=[]
    for j in range(h):
        for z in I:
            rhs.append(np.kron(z,Tcoef[g,j]*Xnew[:,j])%P)
    for j,l in cross:
        rhs.append(np.kron((j-l)*I[0],Tcoef[g,l]*Xnew[:,j])%P)
    RHS=np.array(rhs,dtype=np.int64).T
    X,p=rr(np.concatenate([J,RHS],axis=1))
    assert p[:len(J)]==list(range(len(J)))
    oldrank.append(len(J))
    F.append(Q@X[:,len(J):]%P)
T=[]
for g in range(m):
    for j in range(h):
        for u in (Xnew[:,j],D[g]@Xnew[:,j]%P):
            w=np.zeros((m,A),dtype=np.int64);w[g]=u
            T.append(w.reshape(-1))
for j in range(h):
    for u in np.eye(A,dtype=np.int64):
        T.append(np.concatenate([int(Tcoef[g,j])*u for g in range(m)])%P)
T=np.array(T,dtype=np.int64).T
F=np.concatenate(F,axis=0)
rt=len(rr(T)[1]); rf=len(rr(np.concatenate([T,F[:,:h*C0]],axis=1))[1]);rall=len(rr(np.concatenate([T,F],axis=1))[1])
print("A,h,B,C0",A,h,B,C0,"prime",P,"seed",240103)
print("old J local ranks",oldrank)
print("new true core tangent rank",rt,"expected",h*(A+B-h))
print("old source gain",rf-rt,"expected",h*C0)
print("new pair-cross gain",rall-rf,"expected",h*(h-1))
assert rt==h*(A+B-h) and rf-rt==h*C0 and rall-rf==h*(h-1)
C=C0+1;r=A*B//2+h
print("ordinary floor",r,"ambient",A*B*C,"raw",r*(A+B+C-2))
assert A*B*C//(A+B+C-2)==r
print("PASS")
```

Actual exit code 0:

```
A,h,B,C0 5 1 16 19 prime 1009 seed 240103
old J local ranks [95, 95, 95, 95, 95, 95, 95, 95]
new true core tangent rank 20 expected 20
old source gain 19 expected 19
new pair-cross gain 0 expected 0
ordinary floor 41 ambient 1600 raw 1599
PASS
```
