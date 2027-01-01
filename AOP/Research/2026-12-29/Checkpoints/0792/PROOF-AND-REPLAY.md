# Genuine cross-word Hamming transfer from high tangent relations to low conormals

PAPER extension of independently audited CP0783 ExtraWordGaleTransfer (Git 6fd131e266c879211ceedbfb6cb967872afc1206), which itself uses actual CP0773 pair Hom and private circuits (Git ef41a90c55700ace315b36f8c8267b0fd1d5aeae). It also uses the elementary analytic Schur-complement transfer principle and the physical designated-factor motion idea of CP0784. Unlike CP0783 it repairs actual mixed signs BETWEEN different words, subject to an explicit incoming-pivot and same-fiber flow gate. No arbitrary all-sign claim, no Lean, no H3 change.

## 1. Exact statements, generalized packet allocation

Keep true physical A,B,C dims a,B,c, a≥4, arbitrary actual extras E_j dimensions e_j≥2, P=∏e_j,H=Σ(e_j−1), and coordinate-word owner counts r_w, total r. Use CP0783 notation q_w=aB−r_w=d_w n_w+δ_w, d_w=(a−1)B−r_w−a+2, n_w≥2, 0<δ_w<d_w, k_w=d_w−δ_w, I_w=sum of r_v over true Hamming neighbors of w, o_w=r−r_w−I_w. All CP0773 physical two-group reserve and circuit/Rado gates (G) in CP0783 §1 are retained at EVERY word. Define true word dimension gap
    G_w=aB c−r_w(a+B+c−2)−I_w.
Negative G_w means a high (overfull tangent, actual relation kernel), positive means low (underfull tangent, actual conormal cokernel), not a defect conclusion.

Unlike CP0783, in each word choose ANY integer packet count b_w∈[0,floor(I_w/q_w)]. Retain R_w=I_w−q_w b_w remaining incoming owners (possibly R_w≥q_w). Let h_w=r_w−c+b_w, s_w=r_w−n_w h_w and require h_w≥1. For each word require EITHER the old mixed core gate h_w≥2,0<s_w<h_w OR the pure-deficit core gate r_w≤n_w h_w. The latter applies only to high/zero signs; every positive word below uses the mixed core gate. For the mixed case, CP0783's actual word map has the same maximal rank as previously proved even when b_w is not maximal: only the number of independent perfect packets and residual hyperplanes changes. All local Hom and scalar target proofs are per target and finite; no R_w<q_w inequality was used. For the pure-deficit case partition the own r_w AB owners among h_w channels with at most n_w per channel (empty channels permitted). CP0773's true n_w deficit-group independence open, by deleting some owner subspaces, supplies generic independence for every smaller group. Its rank-open for a chosen n_w group is nonempty under the same physical gates (use an auxiliary n_w+1 surplus group, as in the CP0773 local pair proof; the total r_w has at least those labels from its local selection gate). A pure-deficit core then injects, as do all isolated remaining neighbor hyperplanes. Distant and packed components are isomorphisms. Therefore the entire word map injects, attaining expected word rank in its sign. Its gap is ≤0 automatically since all these diagonal components inject. This supplies high words even when r_w/n_w does not lie in the earlier mixed channel interval. There is still no assertion for core occupancy s_w≥h_w beyond other prior exact theorems.

Keep h_global=r−c>0. For each fixed word CP0783 gives a nonempty joint AB-label/Gale rank-open of the word's exact expected tangent span (all physical packet channels and own/neighbor labels as there). The preceding extension adds the two precise actual probe-rank freedoms proved below.

## 2. True high relation coordinates and low evaluations on distant owners
Write U=A⊗B and X_w=span of its r_w actual own AB radials x_i, independent at every word; Q_w=X_w^⊥, dim q_w. Take common Gale matrix G of r rows and h_global columns, full rank and every row-deletion full rank; the actual C label z_i is the image of coordinate e_i in C=ℂ^r/im G. CP0783 gives exact word normal map Ψ_w with domain ⊕_i N_(i,w) and target Q_w⊗ℂ^h_global; distant N=Q_w, neighbor N=Q_w∩ann(x_i), own N true AB owner normal dim d_w. A maximal-rank word realizes high tangent kernel dimension −G_w or low conormal dimension G_w. This is true on the common open in the full AB,G parameter product. We prove:
* HIGH: for any chosen t≤min(−G_w,R_w) distinct incoming neighbor owner labels, the coefficient functions of their incoming simple radial columns on that word's actual full tangent relation kernel are independent on a nonempty actual rank-open.
* LOW: for any chosen t≤G_w distinct DISTANT owner labels, the evaluation functionals F↦F(z_i)(x_i) on that word's actual conormal are independent on a nonempty actual rank-open.
Both are statements in the same physical data, not an arbitrary orientation of their dual spaces. The rank-open nonemptiness can be proved separately per chosen subset/word, so all finitely required conditions intersect with all word-rank/owner/Gale opens on one common actual irreducible parameter product.

### 2a. Identification of high relations with dual Gale cokernel
Modulo the r_w independent C-arm spaces X_w⊗C, the original word tangent matrix sends tuples s_i to Σ_i s_i⊗z_i in Q_w*⊗C, where
    s_i∈N_(i,w)^⊥,
and the possibilities are the projected own AB derivative span, the true line span(x_i mod X_w) for a neighbor, and zero for a distant owner. Own projected AB derivative dim q_w−d_w=a+B−2 by the actual normal dimension (thus no non-radial column loss after quotient). Neighbor projected radial nonzero by genericity. Kernel of this tuple map is precisely the tuples s_i=Λ G_i^T, for a unique map Λ:ℂ^h_global→Q_w*, with each such s_i in its specified subspace, because ker(ℂ^r→C)=im G and G has full rank. These Λ are exactly the annihilators of im Ψ_w. Lifting to actual original word tangent-column relations is unique because X_w⊗C has the independent C-arm basis; select for each own mark AB derivatives modulo its own radial as the remaining core basis. Thus the actual coefficient of an incoming neighbor radial is precisely the scalar on its line x_i mod X_w in Λ G_i^T. This proves the exact relation coordinate identity and the correspondence with true tangent kernel.

### 2b. High incoming coefficients
For this local rank-open witness (not assumed common final G), choose the R_w isolated neighbors to include all desired t labels; pack all other chosen neighbors in the prescribed b_w full packets. If pure-deficit core, Ψ_w is injective and each isolated neighbor contributes an independent scalar cokernel coordinate. Taking Λ supported on that channel with the true projected radial functional x_i mod X_w gives the desired independent relation coefficients.

If mixed core, use CP0783 full arbitrary Hom control from core surplus kernels to the total core-deficit plus isolated-hyperplane coker. Since the high sign means total coker minus total surplus kernel dimension is −G_w≥t, choose the maximal-rank transfer image avoiding the chosen t scalar cokernel coordinates (i.e. contained in their common annihilator in the total coker). This is possible by arbitrary Hom control and the literal dimension inequality. Their scalar dual vectors therefore lift to global cokernel dual Λ: for the block triangular map with onto A and injective B, a functional on coker B annihilating the transfer of ker A extends uniquely to the A rows by solving Λ_A A=−Λ_B L. This is exact (the RHS kills ker A). On the selected neighbor channels, the lifted dual vectors have exactly the independent prescribed scalar coordinates. Each chosen neighbor's Gale row is its pure dedicated channel vector, so the relation coefficient functions in §2a have the required independent values. This proves nonempty rank-open of this coefficient map on the actual AB and G variables. One can compute it equivalently via Λ G_i proportional to each projected x_i, before imposing row-deletion Gale opens, so a local specialized G rank-only witness causes no issue if it had zero last quotient vectors. Actual common G is chosen after intersecting all row-deletion and rank opens.

### 2c. Low distant evaluation coefficients
For this local rank-open witness, start with CP0783's mixed core surplus→deficit transfer of maximal rank. The resulting low conormal is identified with the kernel K_low (dim G_w) of that transfer map on the sum K_sur of actual surplus circuit kernels; all other component coordinates are uniquely solved. Each distant owner j initially owns a dedicated full-Q_w channel. Add freely chosen extra coefficients of surplus-owner rows into j's channel. Because its own N_(j,w)=Q_w and perfect onto channel, the equation solves its tuple component uniquely as
    u_j=−Σ_(surplus i) λ_(i,j) u_i.
This never changes the transfer constraints defining K_low, or its rank/dimension; it only changes the actual conormal components in those full distant channels.

For each surplus kernel and each selected distant radial x_j, the scalar control map is onto Hom(K_sur_i,ℂ) by the exact CP0783 §4 added proof of private circuits and true radial evaluation. The proof did not require x_j to be an actual neighbor; its only condition was that the other AB radial is independently variable from the own AB labels. Distant x_j satisfies precisely that. In the local physical pole specialization evaluate each chosen private simple normal using a genuine pure AB vector supported on the singleton deficit coordinates in B, so their nonzero evaluations persist while reading no artificially scaled ordinary coordinate. This gives the same finite nonempty scalar Hom open for these labels. Intersect over all required surplus/distant pair choices on the true owner tuple. Thus, independently for each selected distant owner j, coefficient choices can yield any linear form on K_sur via u_j(x_j), hence any restriction to its actual fixed subspace K_low. For t≤G_w choose t independent forms there. As F(z_j)=u_j exactly by CP0783 Gale correspondence, these are precisely the chosen distant radial evaluation probes. This proves the required nonempty rank-open on actual AB/G and row-deletion opens can later intersect. It does not presume that distant radial constraints are present at the low word (they are absent, enabling the nonzero probe).

## 3. True designated physical factor movement and exact word transfer

Fix one designated extra factor index j0; require at least two actual extra factors for the nontrivial incoming movers below. Fibers are all words with the same coordinates except j0, each a complete Hamming line. Within each fiber choose any integer flow from high words to low words in that SAME fiber. Each unit of flow chooses a distinct incoming neighbor OWNER at the high word, from a word differing from it along some physical off-designated axis l≠j0. A mover owner is used for at most one flow unit within the fiber. This imposes the exact outgoing capacity at each high:
    κ_w = min(−G_w, R_w, J_w),
    J_w = sum r_u over u~w differing in an axis l≠j0.
At each low incoming capacity is G_w. Each high and low in the fiber differ only in j0 index, so any high in it can send to any low in it. Distinct high words in the same fiber have different j0 positions, hence their chosen off-axis incoming owners are disjoint actual labels (and cannot be neighbors of another high word in this fiber). Flow choices therefore exist to realize any desired amount up to min(sum_high κ_w, sum_low G_w) in that fiber, with greedy integer routing. Across DIFFERENT fibers some mover labels might recur; this will be handled by simultaneous rank-opens, not a false independence assumption.

For each flow unit w→w′ let i be its chosen owner from word u. u differs from w only along l≠j0 and hence is a DISTANT word from w′ (distance two, along both l and j0). For every high word gather its chosen incoming movers, use §2b to require their real relation coefficient functions a_i independent on its actual kernel. For every low word gather all incoming flow movers (distinct within this fiber), use §2c to require their evaluations b_i(F)=F(z_i)(x_i) independent on its actual conormal. All these are separately proved nonempty opens on the full actual AB/G product. Intersect with every word-rank open, physical base normal/fullpivot, and common actual Gale row-deletion opens. Thus ONE tuple of actual AB marks and one G has all required actual high relation coordinates and low distant eval coordinates simultaneously. No assumption of independent orientations conditioned on two words' spans.

Now keep this common tuple of actual A,B,C owner labels fixed. Move ONLY each owner's physical j0 extra factor, a linear path
    E^(j0)_(u_j0) → E^(j0)_(u_j0)+ε Σ_(β≠u_j0) η_(i,β) E^(j0)_β
with private actual rates. All other true factor labels are fixed, including C=ℂ^r/im G and all z_i. The point stays pure in every physical factor. Core ABC tangent basis columns in its owner word, and all actual single extra-factor replacements at every off-original basis coordinate, remain a full independent formal tangent basis per mark for small ε (the moved coordinate retains coefficient 1 along its original index). At ε=0 the matrix decomposes into actual word tangent matrices. A core ABC column derivative moves only to the word with changed j0 coordinate; a designated j0 replacement has zero dependence on this motion; an off-axis replacement has derivative in the word with exactly its original replacement plus the designated index shift. Thus all first-order kernel→cokernel transfer is BLOCK DIAGONAL by the designated fibers: any nonzero displacement changes only j0 of the ORIGINAL tangent-column word. There is no cross-factor distance-two spill between different source/target fibers in the column deformation. The mover's point word and its target might be distance two, but its existing off-axis replacement column originates at the high word.

For a SINGLE fixed fiber, activate only those rates η_(i,w′_j0) chosen by its flow units, each once. For a high w in this fiber, its mover i located at u outside the fiber is present at w only through its incoming off-axis derivative (replace l by w_l). That actual tangent radial column at ε is
    x_i⊗z_i⊗[ E_w + ε η_(i,w′_j0) E_(w′) ],
since the designated factor alone moves and the off-axis replacement is fixed. It contributes to the low target derivative pairing with F exactly a_i⊗b_i (scalar coefficient a_i on the high relation, evaluation b_i on the low conormal). The same mover cannot have any incoming column in ANOTHER high word in the same fiber, since there it differs in two axes; it has no own ABC columns there because its owner word is outside the fiber. Thus after setting the chosen rates to 1 and other rates zero for this witness, the fiber's induced first-order kernel→cokernel map is the sum of these rank-one terms over its flow units. The covectors a_i on ⊕ high kernels are independent (independently per high), and the output vectors b_i in the low tangent cokernels (dual of actual conormals) are independent (independently per low). Hence this sum has rank exactly the number of flow units: select source inputs dual to the independent a_i to hit those independent b_i. No rank-one domain restriction is needed, no artificial common-Hom freedom asserted. These are actual scalar owner movements, not arbitrary independent tangent derivative replacements.

A mover might also affect another fiber through its own ABC columns or another off-axis incoming column; however the transfer is block diagonal BY FIBERS. For a fixed fiber the chosen rates witness its corresponding rank minor is nonzero, irrespective of impacts on other fibers. With the common actual tuple already fixed, each fiber's desired minor is a nonzero polynomial in shared movement variables. Finitely many such opens intersect even though some label rates might be shared across fiber witnesses. Thus choose a single common actual movement satisfying every fiber rank simultaneously. This resolves the issue of sharing an incoming owner between different fiber-local construction witnesses.

The actual global first-order map is the original full tangent matrix derivative restricted to its central kernel and projected to its central cokernel. By the analytic Schur-complement lemma, a rank-t such map gives rank increase at least t for finite nonzero ε: pivot eliminate the central rank block, the residual Schur block equals ε times the computed true induced map plus O(ε²); a t-minor has nonzero leading coefficient. All motion coefficients remain finite and all point labels actual pure. Thus true mixed-sign rank is repaired by actual movement, not just a formal direction test.

## 4. Exact sufficient global closure criterion
Let K=Σ_high (−G_w), C0=Σ_low G_w. Central actual rank shortfall from globally expected at r is min(K,C0), since its word ranks are each maximal and Σ G_w equals global ambient minus formal column count. With fibers f of the designated physical index, let
    F_f = min( Σ_(high w∈f) min(−G_w,R_w,J_w),  Σ_(low w∈f) G_w).
If Σ_f F_f≥min(K,C0), equality follows automatically, and the above actual first-order transfer attains global expected rank. Otherwise the proof still gives a certified rank improvement at least Σ_f F_f, not a defect claim. An empty high/low set is covered by earlier common-sign theorem. This sufficient criterion applies to arbitrary signs and arbitrary extras under the explicit CP0773 local gates, packet choices, and off-axis capacity. It does not require all words same sign. It is symmetric in target rank sign (high relations repaired or low cokernels filled depending global sign). If verified at both adjacent actual criticals, all ranks follow by full-mark deletion/addition. Remaining restrictions include the designated actual axis and fiber flow capacity, finite off-axis neighbor labels, and local normal gates; we do not claim mixed movement in many axes with distance-two second-order corrections.

## 5. Concrete genuinely mixed-sign critical upper
Actual format (8,31,203,2,3), P=6,H=3, ambient 302064, affine dimension 243. True nonperfect ceil is r=1244, floor1243 (floor product 302049). Use actual word grid 2×3, designated physical 3-axis. High words (0,0),(1,0) have 208 own AB owners each; four other words have 207. Total 1244. Every word's incoming count I_w=622.

High data each: v=9,d=3,B0=22,q=40,n=13,δ=1,U=7,V=6,w0=1,k=2,t=1,e=1,J=13; CP0773 gates J≤21, B0−J=9>3, a=8 and 9≥U7, V6≥3, v−kt=7≥3, d≤v−δ=8, v≥2. Choose b_w=10 (not maximum15), R_w=222, h_w=208−203+10=15, s_w=208−15·13=13 strictly mixed. Core surplus total K=13·2=26, core deficits2·1=2, remaining neighbor scalar deficits222, so actual high G=−198. Independent incoming relation probes can use any84 distinct selected off-axis owners (R222≥84).

Low data each: v=10,d=4,B0=21,q=41,n=10,δ=1,U=5,V=5,w0=1,k=3,t=1,e=1,J=11; gates J≤20, B0−J=10>4, 2n+1=21≤21, V5≥4, v−kt=7≥4, d≤9,v≥2. Choose b_w=15, R_w=7,h_w=207−203+15=19,s_w=207−19·10=17 mixed. Core surplus51, core deficit2 plus R7, giving low G=42. The low conormal (dim42) can have independent evals on ANY chosen 42 distant actual radial owner labels.

Each designated fiber (fixed first extra index) contains one high and two lows. Its high word has one off-axis binary neighbor, the opposite high with208 actual owners. Select84 distinct owners from that opposite high and send42 to each low within this fiber by motions along designated physical 3-axis. They are genuinely distant to their assigned low word. High relation kernel198 supplies independent 84 coefficients by R222. Each low conormal42 supplies independent evaluations. Hence each fiber transfers84 independent directions; simultaneous common actual AB,G and rate opens as proved above. Global K=396,C0=168; total transfer 168 closes all low cokernels. Thus true full tangent span at r=1244, the upper critical. This is not a coordinate-only common-sign proof: all central signs are mixed. We do not claim the lower critical of this format, and no complete AOP conclusion.

## Actual finite-field high/low local probe replay for §5
Python3/NumPy 2.3.5, exact GF1009 integer modular elimination only; exit 0. Builds literal independent AB owner radials, normal spaces, actual neighboring packet rank, and core+neighbor pair Hom ranks for each local word. High witness chooses transfer image avoiding84 selected incoming target scalars, then explicitly lifts EACH true projected tangent relation through actual tall normal equations and verifies all owner constraints and the 84×84 incoming coefficient pivot matrix rank84. Low witness solves actual 42 distant pure radial scalar-control evaluations on the true 42-dimensional surviving conormal. These are two SEPARATE local rank witnesses; no claim computationally constructing one common global G or the full 1244-mark tangent matrix. The preceding nonempty-open intersection and actual designated-factor transfer prove the common global result. Script SHA256 71dd156498491d9ca4832eb1900cba2e871bb2b1a3c80e5fc512e106e3aa0b15.

```python
#!/usr/bin/env python3
"""Actual finite-field word-local normal and Gale-transfer replay.
The geometric proof applies to characteristic zero; these are bounded exact minors.
Requires Python3 + NumPy for modular matrix arithmetic, no nonmodular ranks.
"""
import numpy as np
MOD=1009
class Source:
    def __init__(self,s):self.s=s
    def v(self,n):
        o=[]
        for _ in range(n):
            self.s=(1664525*self.s+1013904223)&0xffffffff
            o.append(1+self.s%(MOD-1))
        return np.array(o,dtype=np.int64)
def rr(A):
    T=np.array(A,dtype=np.int64,copy=True)%MOD
    n,m=T.shape;i=0;js=[]
    for j in range(m):
        p=next((x for x in range(i,n) if T[x,j]),None)
        if p is None:continue
        T[[i,p]]=T[[p,i]]
        T[i]=T[i]*pow(int(T[i,j]),-1,MOD)%MOD
        fac=T[:,j].copy();fac[i]=0
        T=(T-fac[:,None]*T[i,None,:])%MOD
        js.append(j);i+=1
        if i==n:break
    return T,js
def rank(A):return len(rr(A)[1])
def ker(A):
    T,js=rr(A);n=T.shape[1]
    fs=[j for j in range(n) if j not in js]
    K=np.zeros((n,len(fs)),dtype=np.int64)
    for i,j in enumerate(fs):
        K[j,i]=1
        for p,k in enumerate(js):K[k,i]=-T[p,j]%MOD
    return K
def solve(A,b):
    T,js=rr(np.column_stack([A,b]))
    m=A.shape[1]
    assert len(js)==A.shape[0] and all(j<m for j in js)
    x=np.zeros(m,dtype=np.int64)
    for i,j in enumerate(js):x[j]=T[i,m]
    assert np.array_equal(A@x%MOD,b%MOD)
    return x
def outer(a,b):return np.outer(a,b).reshape(-1)
"""Exact local high/low probe checks for mixed-word upper 1244."""
def solve_tall(A,b):
    T,js=rr(np.column_stack([A,b]))
    m=A.shape[1]
    assert js==list(range(m))
    x=T[:m,m].copy()
    assert np.array_equal(A@x%MOD,b%MOD)
    return x

def prepare(r,pack,seed):
    a,B,c=8,31,203
    I=622;q=a*B-r;v=(a-1)*B-r;d=v-a+2
    n,delta=divmod(q,d);k=d-delta;R=I-pack*q;hc=r-c+pack;s=r-hc*n
    assert n>=2 and 0<delta<d and 0<s<hc
    g=a*B*c-r*(a+B+c-2)-I
    src=Source(seed)
    own=[(src.v(a),src.v(B)) for _ in range(r)]
    Q=ker(np.array([outer(x,y) for x,y in own]))
    assert Q.shape==(a*B,q)
    normals=[]
    for x,y in own:
        arms=np.array([outer(z,y) for z in np.eye(a,dtype=np.int64)]+[outer(x,z) for z in np.eye(B,dtype=np.int64)])
        N=ker(arms@Q%MOD);assert N.shape==(q,d);normals.append(N)
    incoming=[outer(src.v(a),src.v(B))@Q%MOD for _ in range(I)]
    for j in range(pack):assert rank(np.array(incoming[j*q:(j+1)*q]))==q
    incoming=incoming[pack*q:];assert len(incoming)==R
    groups=[];at=0
    for l in range(hc):
        length=n+(l<s);ids=list(range(at,at+length));at+=length;groups.append(ids)
    assert at==r
    high=[];low=[]
    for l,ids in enumerate(groups):
        M=np.column_stack([normals[j] for j in ids])
        if l<s:
            K=ker(M);assert K.shape==(len(ids)*d,k)
            high.append((l,ids,M,K))
        else:
            C=ker(M.T).T;assert C.shape==(delta,q)
            low.append((l,C))
    for j,z in enumerate(incoming):low.append((hc+j,z.reshape(1,-1)))
    G=np.zeros((r,hc+R),dtype=np.int64)
    for l,ids in enumerate(groups):G[ids,l]=1
    return (src,r,d,q,R,hc,s,k,delta,g,Q,normals,incoming,high,low,G)

def effect(normals,d,ids,K,C):
    cols=[]
    for h,i in enumerate(ids):
        z=normals[i]@K[h*d:(h+1)*d]%MOD
        cols.append((C@z%MOD).reshape(-1))
    return np.column_stack(cols)

def route(data,desired):
    src,r,d,q,R,hc,s,k,delta,g,Q,normals,incoming,high,low,G=data
    at=0
    for j,C in low:
        wid=C.shape[0]
        for gidx,(i,ids,M,K) in enumerate(high):
            A=effect(normals,d,ids,K,C)
            assert rank(A)==wid*k
            lam=solve(A,desired[at:at+wid,gidx*k:(gidx+1)*k].reshape(-1))
            G[ids,j]=lam
        at+=wid
    assert at==desired.shape[0]
    return G

def high_probe():
    data=prepare(208,10,202701018)
    src,r,d,q,R,hc,s,k,delta,g,Q,normals,incoming,high,low,G=data
    E=(hc-s)*delta+R;Kdim=s*k;count=84
    assert (E,Kdim,g)==(224,26,-198) and count<=R
    # choose first 84 isolated incoming channels for coefficient pivots
    choose=list(range(count));blocked=[(hc-s)*delta+j for j in choose]
    remain=[i for i in range(E) if i not in blocked]
    desired=np.zeros((E,Kdim),dtype=np.int64)
    for i,j in enumerate(remain[:Kdim]):desired[j,i]=1
    assert rank(desired)==Kdim and not np.any(desired[blocked])
    G=route(data,desired)
    # build literal dual relations for each selected incoming scalar,
    # correcting the surplus-channel dual rows by actual tall solves.
    probes=np.zeros((count,count),dtype=np.int64)
    for row,j in enumerate(choose):
        ch=hc+j;x=incoming[j]
        Lam=np.zeros((hc+R,q),dtype=np.int64);Lam[ch]=x
        for i,ids,M,K in high:
            target=np.concatenate([-(normals[owner].T@x)*G[owner,ch]%MOD for owner in ids])
            Lam[i]=solve_tall(M.T,target)
        # actual owned normal constraints
        for owner,N in enumerate(normals):
            assert not np.any(N.T@(G[owner]@Lam%MOD)%MOD)
        # incoming constraints: dual in the actual projected radial line
        for j2,x2 in enumerate(incoming):
            val=Lam[hc+j2]
            if j2==j:assert np.array_equal(val,x2)
            else:assert not np.any(val)
        # coefficients on selected neighbor lines
        for col,j2 in enumerate(choose):
            x2=incoming[j2]; pivot=next(i for i in range(q) if x2[i])
            probes[row,col]=Lam[hc+j2,pivot]*pow(int(x2[pivot]),-1,MOD)%MOD
    assert rank(probes)==count
    print("PASS high word 208: core-pair+neighbor controls",len(high)*len(low),"transfer rank",rank(desired),"incoming coefficient rank",rank(probes),"true projected relations")
def low_probe():
    data=prepare(207,15,202701019)
    src,r,d,q,R,hc,s,k,delta,g,Q,normals,incoming,high,low,G=data
    E=(hc-s)*delta+R;Kdim=s*k
    assert (E,Kdim,g)==(9,51,42)
    desired=np.zeros((E,Kdim),dtype=np.int64)
    for j in range(E):desired[j,j]=1
    G=route(data,desired);Klow=ker(desired);assert Klow.shape==(Kdim,g)
    rows=[]
    # 42 distinct actual distant-owner pure AB radials, each its own full channel
    for j in range(g):
        x=outer(src.v(8),src.v(31))@Q%MOD
        C=x.reshape(1,-1);target=Klow[:,j].copy();actual=[]
        for idx,(i,ids,M,K) in enumerate(high):
            A=effect(normals,d,ids,K,C)
            assert rank(A)==k
            lam=solve(A,-target[idx*k:(idx+1)*k]%MOD)
            actual.extend((-A@lam)%MOD)
        rows.append(np.array(actual)@Klow%MOD)
    F=np.array(rows)
    assert rank(F)==g
    print("PASS low word 207: core+neighbor controls",len(high)*len(low),"low kernel",Klow.shape,"distant scalar controls",len(high)*g,"distant evaluation rank",rank(F))
high_probe();low_probe()
```

```
71dd156498491d9ca4832eb1900cba2e871bb2b1a3c80e5fc512e106e3aa0b15  -
PASS high word 208: core-pair+neighbor controls 2912 transfer rank 26 incoming coefficient rank 84 true projected relations
PASS low word 207: core+neighbor controls 153 low kernel (51, 42) distant scalar controls 714 distant evaluation rank 42
```
