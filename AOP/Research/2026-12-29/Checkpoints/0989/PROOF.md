# Ordinary even minimum: old-perfect arbitrary bases in large-axis pairs, commutator-pole recovery of one additional ordinary

Mathematical theorem with one supplemental exact GF1009 replay; not Lean. All choices and perturbations are literal Segre factor labels over characteristic zero. This replaces the small-axis-slab obstruction by removing those fixed A slabs. It proves the true lower adjacent rank for A=6,8 in an explicit infinite family; larger A gives one extra independent rank only. It is not an arbitrary all-format AOP proof.

## Theorem and scope

Let A=2k≥6 be even, B=4N with N≥A+1, and C0=A+B−2, C=C0+1=A+B−1. Let r0=AB/2=kB. Then the ordinary tangent span at r0+1 generic rank-one points of A×B×C has dimension

    (r0+1)(A+B+C−2),

i.e. actual independent affine tangents. Consequently all ordinary ranks ≤r0+1 have expected dimension. For A=6,8 and this B, r0+1 is exactly the ordinary floor critical rank; combined with the already established separate even-minimum upper paired-slabs result (source SHA 81eb62c575bbabd5768acc6671fcbe80eaabbfe5b16a4518787a5dd1a12558aa, requiring B>k(4k−3)), the subfamily B>k(4k−3) has all ordinary secants nondefective. The older upper source is consumed only under that additional gate. For k≥5, this theorem alone does not reach the true floor in general.

Arithmetic: ordinary affine tangent length D=A+B+C−2=2C0+1. AB C / D = r0 + kB/(2B+4k−3). For k=3,4, B=4N≥4(A+1) makes 1≤this final fraction<2. For all k≥3 in the stated range, rank r0+1 is subcritical, since (k−2)B≥4k−3.

Use m=B/2=2N binary B-groups, paired into N two-element pairs. All vector spaces and nonlinear parameter opens below are over C. Nonempty opens of irreducible parameter spaces have common points. Epsilon and tau limits are used only as leading-minor certificates at nearby genuine nonzero values.

## 1. Actual old perfect configuration with large-axis binary groups and arbitrary A bases

Write V=A-space and B-space as direct sum of m binary groups B_g. In each g choose A old ordinary labels with actual x_{g,i} an eigenbasis of a regular semisimple A×A matrix D_g, eigenvalues d_{g,i}, and actual y_{g,i}=(1,d_{g,i}) in B_g. All x vectors are free eigenbasis choices, not simultaneous coordinate A slabs.

The old pure span S0⊂V⊗B is direct across g, dimension mA=r0. Its quotient W0=(V⊗B)/S0 is direct sum of m copies W_g≅V, via the actual map on V⊗B_g

    q_g(X,Y)=Y−D_g X.

Let the old C0-dimensional last space be S⊕⊕_g V_g, dim S=A−2 and each V_g=2. The actual ordinary last marks are Vandermonde labels

    z_{g,i}=s(d_{g,i})+(1,d_{g,i})_g,
    s(d)=(d²,d³,...,d^{A−1})∈S.

They form a basis of Z_g=S⊕V_g because eigenvalues distinct. No marks are formal matrix rows.

At each old owner (h,i), its actual core tangent image U_{h,i} in W0 is the direct sum of:
* W_h=V, since own slice A-arm projects (d_{h,i}I−D_h)V and its actual B arm also supplies x_{h,i};
* in each g≠h, the literal B-arm plane span{x_{h,i},D_g x_{h,i}} (minus sign irrelevant).
No other core columns exist. For every ordered pair g≠h assume [D_g,D_h] invertible; this ensures every external plane genuinely dim2 (a common eigenvector would be in commutator kernel). Therefore dim U_{h,i}=A+2(m−1)=C0.

The old reduced matrix J:⊕_{h,i}U_{h,i}→C0-space⊗W0, u↦Σ z_{h,i}⊗u, decomposes by W_g. The own block supplies Z_g⊗V. For each h≠g the external block modulo Z_g lies in V_h⊗V. Parametrize its owner planes by components a_i x_{h,i}+b_i D_g x_{h,i}, equivalently vectors a,b∈V in the h eigenbasis. Their projected last coordinate equations are

    a+D_g b = u,
    D_h a + D_g D_h b = v.

This square block is invertible exactly if M_{g,h}=[D_g,D_h] invertible. Thus J is an isomorphism. Counting dimensions agrees. Together with actual full old radial C0⊗S0, it is an actual perfect rank witness at (A,B,C0;r0).

## 2. Add one new ordinary at the new last coordinate: exact source kernel and target quotient

Enlarge C=C0⊕<e_new>, add one genuine ordinary with x∈V generic, y equal to (0,1) in every B_g, and last mark e_new. Its core p projects in W0 to the vector with copy x in every W_g. Choose x so it avoids every external plane (possible, A≥6 and finitely many proper planes); then p-bar lies in no individual U_{h,i}. The actual shared radial span grows from S0 to S0+<p>, with one extra independent core. The old reduced domain retains dimensions U_{h,i} after quotient by p-bar. Because J is an actual isomorphism before this quotient, the old C0-side source kernel is exactly

    K=J^{-1}(C0⊗<p-bar>), dim K=C0.

The new ordinary true core tangent modulo S0 is the sum of the following actual subspaces of ⊕_g V:
* own B-arm independently in every g gives L_g=span{x,D_g x};
* A-arm gives one common vector x' in every g (the new y has (0,1) in each).
Let T be their sum, and Q=(⊕_g V)/T. We shall arrange ∩_g L_g=<x>, so dim T=2m+A−1=C0+1. After quotient by p-bar this means the new point has all C0 reduced core tangent dimensions. This checks the new radial and avoids duplicated arm counts.

The only final physical motion will be old last marks z_i→z_i+sigma λ_i e_new. All core labels and new ordinary fixed. The actual old J before quotient stays unchanged; modulo the fixed enlarged shared radial space the whole matrix is block triangular. The exact rank increment from the exhibited source K to target Q is the rank of

    F(z)=Σ_i λ_i (J^{-1}(z⊗p-bar))_i   modulo T,  z∈C0.

No free tangent coefficients are introduced: λ_i are actual scalar last-factor velocities. For each g, use F_g before taking the full T quotient, projected at least modulo L_g. Whenever z∈Z_g, the whole J_g inverse lies in own owners and is a scalar decomposition of x, so F_g(z)∈<x>, hence zero modulo L_g. This remains true when later tilting Z_g, regardless of other groups' marks, as long as J remains invertible.

Assign each group alpha_g∈{0,1}, one of each in every pair. Choose actual controls

    λ_{g,i}=alpha_g d_{g,i}².

The own group's linear interpolation functional on Z_g vanishes on V_g and is alpha_g times the first coordinate of S. For z=(u,v)∈V_h, h≠g, the J inverse external components a,b satisfy the preceding equations with right-hand side (u x,v x). The residual S-components of these external labels must be canceled by genuine own-group components, whose weighted sum exactly subtracts alpha_g times the d_{h,i}²-weighted external components. Consequently the actual transfer in W_g modulo L_g is

    F_{g,h}(u,v)=(alpha_h−alpha_g)
      [u D_h² x + [D_g,D_h²] M_{g,h}^{−1}(vI−u D_h)x].

This is an identity on the actual source K, obtained by b=M^{-1}(vI−uD_h)x, a=u x−D_g b. The own block h=g is zero modulo L_g. In particular for v-direction (u=0,v=1), up to the nonzero sign if opposite alpha,

    F_{g,h}(0,1) = (D_h + M_{g,h} D_h M_{g,h}^{−1})x,

using [D_g,D_h²]=M D_h + D_h M. At the initial shared S configuration, F_g(S)=0 modulo L_g in every group. We now first recover all B directions in ⊕ V_h by paired poles, then exactly those A−2 remaining shared directions by a tilt.

## 3. One pair: two independent actual simple poles in both directions

In one pair write h the primary alpha=1, g the secondary alpha=0. At epsilon=0, choose in a common auxiliary basis

    D_h=diag(distinct t_i),
    D_g=D_h + block_diag(u_j v_j^T),

where the blocks have sizes 3,3, followed by (A−6)/2 blocks of size 2. In each block u_j,v_j have all entries nonzero; use a sufficiently small nonzero scalar factor in their rank-one updates so D_g also regular semisimple with all A eigenvalues distinct. The actual bases x_h and x_g are their respective eigenbases. The eigenbasis of D_g need not equal that of D_h.

Within a block the commutator M=[D_g,D_h] is

    u(v^TD_h)−(D_hu)v^T.

In a 3-block rank exactly 2, right kernel line k is cut out by v^Tk=v^TD_hk=0, left kernel line ell by ell u=ell D_hu=0. All coordinates of these line generators are nonzero by distinct t and nonzero u,v. In each 2-block rank 2, invertible. Thus M has total nullity exactly 2, one in each 3-block.

Perturb D_g by epsilon times a block-diagonal K. In each 3-block, choose K so ell[K,D_h]k≠0 (e.g. a single suitable offdiagonal unit, since all cited coordinates and eigenvalue differences nonzero). Then each block matrix inverse has exactly a simple pole, with nonzero leading rank-one map k ell divided by a nonzero scalar. Other blocks stay invertible. This follows either by the adjugate/determinant first-order expansion or by the kernel/cokernel one-by-one reduced pivot. The reverse commutator is −M, so simultaneously has the exactly analogous two simple poles. Both D_g,D_h remain regular semisimple for small epsilon; actual eigenbasis choices exist locally.

For each singular 3-block,

    [D_g,D_h²]k = u (v^TD_h² k) ≠0.

The scalar is nonzero by invertible 3×3 Vandermonde on v,vD_h,vD_h². In reverse, since D_gk=D_hk and D_g²k=D_h²k,

    [D_h,D_g²]k = −u(v^TD_h² k)≠0.

Also ell D_g=ell D_h. Thus the pole contribution from each directional pair transfer on (u0,v0) has nonzero scalar times the actual vector u_j, with scalar ell_j(v0 I−u0 D_h)x (the reverse uses D_g but ell_j D_g=ell_j D_h). Choose shared x generically so the two linear forms on (u0,v0) from the two 3-blocks are independent. Indeed ell_j and ell_j D_h are independent (all nonzero coordinates, distinct eigenvalues), and x can be chosen independently within the two blocks. So both directional leading maps V_h→P_g and V_g→P_h are isomorphisms onto the respective two-space P=span{u_1,u_2} (the same two-space in this pair's common basis).

Choose x further so P∩L_g=P∩L_h=0. This is nonempty: within a 3-block, x,D_hx modulo line <u_j> are independent for a generic x (choose x supported on two distinct coordinate axes; u_j has a nonzero third coordinate). D_gx−D_hx is in <u_j> on that block, so works for both. The same shared x can satisfy all finitely many category rank opens. In particular each H_g=L_g+P_g has dimension 4.

All matrices in a pair can be simultaneously conjugated by arbitrary GL(V), preserving these facts. This gives independent rotations of the pairs. Matrices remain regular semisimple with generic eigenvalues within each pair. For every off-pair g,h the condition [D_g,D_h] invertible at epsilon=0 is a nonempty open condition: for fixed distinct diagonal spectra of both, put the second diagonal near conjugation by I+tK of its own diagonal, where the first-order commutator is a weighted derangement (all required offdiagonal differences nonzero). It is invertible for generic nonzero t. Since pairs can be rotated independently, this supplies a witness for each off-pair condition without requiring simultaneous diagonalization. Irreducible parameter intersection supplies all off-pair invertibilities at once.

## 4. Global paired modes and reserve groups: no fake generic quotient

Use N≥A+1 pairs. Reserve two secondary groups g1,g2 in distinct pairs for the later tilt, A−4 other pairs for a probe pool (choose their primary alpha=1 groups), and three further independent reserve pairs; these sets are disjoint (2+(A−4)+3=A+1). Choose one group from each reserve pair. Require their three H_g at epsilon=0 to have common intersection exactly <x>. This is a nonempty open condition on actual data: with x fixed nonzero, each pair separately can first be chosen to satisfy the preceding x conditions, then independently rotated by the stabilizer of x. The latter acts as full GL on V/<x>, and hence their H_g/<x> can be arbitrary 3-spaces in dimension A−1≥5. Three generic such 3-spaces have zero common intersection (3*3−2*(A−1)≤−1), e.g. by sequential independent-coordinate placement. This is genuine available group rotation, not arbitrary positioning of a constrained tangent subspace. The necessary finite nonempty opens, including off-pair invertibilities and shared x outside external planes and nonzero coordinates in every eigenbasis, all intersect in the irreducible actual parameter variety: independent pair diagonal eigenvalues, update vectors, conjugating GL matrices, and shared x. Each condition has just been witnessed in that parameter family. The later probe conditions are also nonempty on exactly this same family (next section).

With these choices, as epsilon→0 the map from ⊕ V_h multiplied by epsilon has independent two-dimensional leading image P_g in each paired target group g, and no leading contribution from any off-pair group (their commutator inverse finite). The lead image is exactly direct sum of all P_g. It is independent modulo the full true target T at epsilon=0: if such a vector lies in T, some common x' must satisfy x'∈H_g for every g; reserve groups force x'∈<x>, absorbed in the L_g. Since P_g∩L_g=0, the vector vanishes. This also proves ∩ L_g=<x> and thus the exact T dimension. Therefore all B last private-coordinate directions are independently recovered (mod T) by actual common data. It remains to remove the initial common S kernel, not to recount these directions.

## 5. Off-pair probes span the residual in each selected group

For g=g1 or g2 define the genuine residual quotient at epsilon=0

    R_g=V/H_g, dim A−4.

Each primary h in the probe pool has alpha_h−alpha_g=1. For fixed actual D_g and x with nonzero coordinates in its eigenbasis, as that primary D_h varies freely among regular semisimple matrices, the actual v-direction F_{g,h}(0,1) spans all V, hence its projections span R_g. Here is an explicit nonemptiness proof with no conjectural pure transversality.

In the D_g eigenbasis choose arbitrary distinct diagonal T and D_h=T+delta K where [D_g,K]=P is a permutation matrix for a derangement with only odd cycles. Such a derangement exists: partition A even≥6 into 3 and A−3, both odd at least 3. The prescribed K offdiagonal entries are P_{ij}/(d_{g,i}−d_{g,j}), with arbitrary diagonals. Then M_{g,h}=delta P for delta≠0. Our actual v-output is

    (D_h + P D_h P^{-1}) x,

whose delta→0 limit is (T+P T P^{-1})x. The linear map from diagonal entries of T to those of T+PTP^{-1} is invertible because each permutation cycle has odd length and char0. All x coordinates nonzero, so these vectors fill V as T varies and with pairwise distinct diagonal T form a dense open subset. Therefore any fixed proper subspace of the residual quotient can be escaped by an actual nearby delta≠0 choice, with distinct eigenvalues and invertible commutator. The probe D_h is the primary in its own independent pair: every regular semisimple matrix is a permissible primary via the diagonal+GL parametrization, with its secondary then chosen by the previous rank-one blocks. Thus the witness lies in the same irreducible paired parameter family, not in a fictitious space of arbitrary projected coefficient maps.

For either selected g, take A−4 different probe-primary groups h. Sequentially choose their allowed primary parameters so their v-probes form a basis in R_g; this yields a nonempty open condition. Their paired secondary parameters retain the available rank-one construction. Each selected g's condition is nonempty on the full parameter family with both selected groups and all pairs variable; required denominators M_{g,h} invertible in this witness. By irreducibility, intersect the two selected-g opens and every earlier nonempty open simultaneously. No independent witness is being used as if it were the same tuple without this common open justification.

Now fix pair data at epsilon=0 in that intersection, and then chosen block perturbations giving the two simple poles simultaneously. For epsilon→0 all these off-pair v-probes converge to their just-established values.

## 6. Tilt two actual z-group spans and recover the shared S exactly

Since 2(A−4)≥A−2, choose any injective linear map

    f:S→R_{g1}⊕R_{g2}.

Use the established actual probe bases to write each component as linear combinations with coefficients linear in s∈S. This defines tilt maps Htilt_{g_j}:S→⊕_{h in probe pool} V_h, using only each h's v-coordinate (the coefficient is its basis coordinate in f). Extend each Htilt_{g_j} as zero on V_{g_j}. Change ONLY the actual old last labels of the two selected groups to

    z_{g,i}(tau)=z_{g,i}+tau Htilt_g(s(d_{g,i})).

Keep all core data and the actual control scalars lambda_{g,i} unchanged; all other last labels unchanged. For fixed sufficiently small nonzero epsilon the actual old J at tau=0 is invertible, so remains invertible at nearby tau. Its source-to-target transfer F(tau) is the same exact inverse formula as in §2, rational in tau (we no longer use the explicit no-tilt J decomposition to invert it).

For every s∈S, s+tau Htilt_g(s) belongs to the tilted selected group's own span Z_g(tau), so the exact own-only argument of §2 gives

    F_g(tau)(s) = −tau F_g(tau)(Htilt_g(s))   modulo L_g^{core},

where L_g^{core}=span{x,D_g x}. For any unselected group its own span still contains S, so F_g(tau)(s)=0 modulo L_g^{core} identically. Consequently the derivative at tau=0, on the old kernel S, is precisely the two selected-group maps s↦−F_g(0)Htilt_g(s), supported only in those two target quotients. They involve only off-pair probes, so have finite epsilon limits, whose images in R_{g1}⊕R_{g2} are exactly −f.

We verify the combined minor on the SINGLE physical tuple. For fixed epsilon, at tau=0 use the B private source basis (all V_h) and the A−2 shared S basis. Consider the private columns epsilon F(0)|_{⊕V_h}, and the shared derivative columns ∂_tau F(0)|_S, in the full target modulo T(epsilon). In their epsilon→0 limits, the first columns give isomorphisms onto P_g independently in every group. The shared columns vanish modulo local L_g^{core} outside the two selected groups and project there by the injection −f into R_{g1}⊕R_{g2}. Any alleged linear relation among these limits modulo T(0) has one common A-arm vector x'. Looking at the three unselected reserve groups forces x'∈∩H_g=<x>; hence it is already zero modulo the L_g^{core}. Modulo H_g in the selected groups, injectivity of −f then forces every S coefficient zero. Finally independence of all P_g modulo L_g^{core} forces the private coefficients zero.

This proves a nonzero limiting rank-C0 minor modulo the true T. If desired avoid varying quotient coordinates: append actual local B-arm basis vectors (x,D_g(epsilon)x) per group and actual common A-arm basis modulo x (fixed A−1 vectors) to the transfer columns in ⊕_g V. At epsilon=0 these T columns are independent by reserve intersection; the preceding argument says the combined columns are independent. All appended columns continuous. So choose one sufficiently small nonzero epsilon with the combined rank intact, every commutator invertible, every actual owner plane 2-dimensional, x outside every external owner plane, and the old J iso. Limits use rational commutator expressions and fixed pair perturbations at this stage, so a finite collection of nonzero minors gives genuine such epsilon. In fact every external plane also has dimension 2 at epsilon=0: between pairs use full commutator; within a pair a common eigenvector would have to be a coordinate vector of D_h, but no coordinate vector is an eigenvector of its block's rank-one update (all u,v entries nonzero and all blocks have size≥2). Thus generic x avoids all finitely many actual proper external planes already at zero, an open condition in the same parameters, and avoidance persists at small epsilon. There is no invalid quotient at a degenerate source.

For this fixed epsilon, now take tau≠0 sufficiently small. F(tau)|private tends to F(0)|private and tau^{-1}F(tau)|S tends modulo local L_g^{core} to the shared derivative just computed. The latter limit follows the exact identity above, not a guessed Taylor coefficient. Appending the fixed true T columns, the limit is independent, hence actual F(tau) is injective (rank C0). The old J is still iso, all actual labels generic-open, and new point tangent remains dimension C0 modulo enlarged shared radial. Finally move old last labels by sigma controls as in §2. Any nonzero sigma realizes this exact gain C0 by the triangular block structure.

## 7. Final rank and implications

The shared radial contributes C(r0+1) independently. The old owner reduced tangent domain still has dimension r0 C0 (no U_i contains p-bar), and the new owner reduced tangent contributes C0, proved from dim T=C0+1. Its C0-side old map was full to C0⊗(W0/<p-bar>), with kernel dimension C0. Just proved actual transfer on that kernel injects into the true new target quotient by the new point's tangent. Thus the whole reduced map is injective; the actual ordinary tangent dimension is

    C(r0+1) + C0(r0+1) = (r0+1)(A+B+C−2).

All claims hold at genuine nearby nonzero characteristic-zero parameters; the generic rank-open conclusion follows. Subsets of an independent tangent tuple remain independent, hence all lower ranks. The previously proved genuine upper critical family may supply all higher ranks under its own conditions; it is not assumed in this lower proof.

No general lower rank r0+h for h≥2 is established here. The present pole mechanism recovers two dimensions per private binary-last coordinate block for one new point, and its extension to several new points needs a new true larger local transfer; merely multiplying the rank count is invalid.

## 8. Supplemental single exact modular replay (independent of asymptotic proof)

The accompanying script reconstructs the exact reduced J_g from actual A eigenbases, binary B marks, genuine Vandermonde z-labels with two groups tilted, and the true scalar old z motions, at A=6,B=28,C0=32 over GF1009. It does NOT attempt to numerically prove the infinite family or emulate the particular epsilon-pole degeneration; it is an independently chosen finite actual point in the same general B-group geometry. It confirms each old local J rank192, true new core tangent rank33, appended actual transfer rank65 (gain32), and actual ordinary floor85: ambient5544 versus raw tangent5525. The script uses only exact prime-field elimination; all constructed matrices and data are reproducible from fixed seed, actual labels explicit. See following source and output.


```python
import numpy as np
P=1009
rng=np.random.default_rng(240101)
A,N=6,7
m=2*N; B=2*m; C0=A+B-2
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
x=rng.integers(1,P,A)
for g in range(m):
    assert np.all(inv(basis[g])@x%P)
I=np.eye(C0,dtype=np.int64)
# direct actual z-label data. Group g has private V_g two coordinates.
Z=[]; lam=[]
tilt={}
for g in (0,2):
    L=rng.integers(0,P,(C0,A-2))
    L[:A-2]=0; L[A-2+2*g:A+2*g]=0
    tilt[g]=L
for g in range(m):
    z=[]; l=[]
    for t in eig[g]:
        t=int(t)
        s=np.array([pow(t,j,P) for j in range(2,A)],dtype=np.int64)
        v=np.zeros(C0,dtype=np.int64);v[:A-2]=s
        v[A-2+2*g]=1; v[A-1+2*g]=t
        if g in tilt: v=(v+tilt[g]@s)%P
        z.append(v); l.append((g%2)*t*t%P)
    Z.append(z);lam.append(l)
F=[]; oldrank=[]
for g in range(m):
    J=[]; Q=[]
    for h in range(m):
        for i in range(A):
            if h==g:
                us=np.eye(A,dtype=np.int64).T
            else:
                u=basis[h][:,i]
                us=[u,D[g]@u%P]
                assert len(rr(np.array(us).T)[1])==2
            for u in us:
                J.append(np.kron(Z[h][i],u)%P)
                Q.append(lam[h][i]*u%P)
    J=np.array(J,dtype=np.int64).T; Q=np.array(Q,dtype=np.int64).T
    RHS=np.array([np.kron(z,x)%P for z in I],dtype=np.int64).T
    X,p=rr(np.concatenate([J,RHS],axis=1))
    assert p[:len(J)]==list(range(len(J)))
    oldrank.append(len(J))
    F.append(Q@X[:,len(J):]%P)
T=[]
for g in range(m):
    for u in (x,D[g]@x%P):
        w=np.zeros((m,A),dtype=np.int64);w[g]=u
        T.append(w.reshape(-1))
for u in np.eye(A,dtype=np.int64):
    T.append(np.tile(u,m))
T=np.array(T,dtype=np.int64).T
F=np.concatenate(F,axis=0)
rt=len(rr(T)[1]); rf=len(rr(np.concatenate([T,F],axis=1))[1])
print("A,B,C0",A,B,C0,"prime",P,"seed",240101)
print("old local J exact square ranks",oldrank)
print("new true core tangent modulo old pure span",rt,"expected",A+B-1)
print("augmented actual movement rank",rf,"gain",rf-rt,"expected",C0)
assert rt==A+B-1 and rf-rt==C0
C=C0+1; r=A*B//2+1
print("ordinary floor",r,"actual ambient",A*B*C,"independent tangent dimension",r*(A+B+C-2))
assert A*B*C//(A+B+C-2)==r
print("PASS")
```

Actual exit code 0:

```
A,B,C0 6 28 32 prime 1009 seed 240101
old local J exact square ranks [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]
new true core tangent modulo old pure span 33 expected 33
augmented actual movement rank 65 gain 32 expected 32
ordinary floor 85 actual ambient 5544 independent tangent dimension 5525
PASS
```
