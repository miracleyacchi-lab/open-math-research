# Actual CP0773 Gale transfer with arbitrary physical extras, near-critical hyperplane packing

PAPER theorem. Extends CP0773's genuine arbitrary Hom control theorem, immutable commit ef41a90c55700ace315b36f8c8267b0fd1d5aeae, AOP/Research/2026-12-29/Checkpoints/0773/PROOF.md, specifically §§2–6 (independently audited physical pole chart, private circuit, deficit Rado and pair control). No Lean or H3 changes. The new result treats the mixed normal-channel signs inside each actual physical word and explicitly packs incoming hyperplanes into perfect packets before transfer. It does not assert arbitrary cross-word sign repairs.

## 1. Exact statement for arbitrary physical extra list
Take true physical A,B,C dims a,B,c, a≥4, and arbitrary finite actual extra factors dimensions e_1,...,e_l≥2, P=∏ e_j, H=Σ(e_j−1) (empty allowed). Choose bases in these extra factors, and distribute r arbitrary marks among their P coordinate words using integer owner counts r_w, r=Σ r_w. At word w the extra labels are precisely its chosen pure coordinate word. Let I_w=Σ_{v~w} r_v, where v~w differs in exactly one physical extra coordinate, and o_w=r−r_w−I_w. These are counts of distinct actual neighboring owners and distant owners, respectively. For each word set
    v=(a−1)B−r_w, d=v−a+2, B0=B−v, q=B+v=aB−r_w,
    q=n d+δ, n≥2, 0<δ<d, U=floor(B0/d), V=n−U≥1, w0=B0−Ud,
    k=d−δ, t=ceil(δ/2), e=δ mod2, J=2V+1.
Here word-local variables are evaluated separately for each word; w0 is a remainder, not the word index. Assume the actual CP0773 local physical gates at every word, precisely 0<v<B, d>0,
    J≤Ud, B0−J>d,
    either 2n+1≤B0 or (a≥5 and B0−J≥U),
    V≥δ k+e, v−kt≥d, d≤v−δ, v≥2δ.                (G)
Write I_w=q b_w+R_w by Euclidean division, 0≤R_w<q, and define the LOCAL core channel number
    h_w=r_w−c+b_w,   s_w=r_w−h_w n.
Require h_w≥2 and 0<s_w<h_w (the true mixed interval for that word's core channels). The novel b_w adjustment is necessary; assigning every neighbor a separate channel without this packing need not work near criticality. Also require c≥1 and h_global=r−c>0 (automatic here since each h_w consumes channels as checked below).

Then there is an actual full-format rank witness whose conormal dimension is exactly
    Σ_w max(0,G_w),   G_w=aB c−r_w(a+B+c−2)−I_w.
In particular if all G_w≥0 it attains independent expected full tangents, and if all G_w≤0 it spans the entire tensor ambient. Indeed Σ G_w=P aB c−r(a+B+c+H−2). This includes uniform allocation r=P r0, where all word signs agree, and any nonuniform allocation satisfying the exact common word-sign gate. A mixed set of G_w positive and negative is not a secant-defect conclusion. Generic rank may improve by physical movement among words.

## 2. Exact wordwise Gale formulation
Work initially with true base marks in A⊗B⊗E, E the original extra-factor Segre. The A,B factors on each owner are independently variable actual pure factors. The chosen extra word lines give a direct-sum splitting of the base tensor ambient into P copies of A⊗B. In word w the r_w actual AB radials are generically independent (r_w<aB and true pure products span); the whole base radial span has dimension r and its annihilator Qspace decomposes as direct sum of Q_w=ann(the r_w AB radials in word w), dim q_w=q.

For any actual owner i with base word v, let N_i be the true normal subspace inside Qspace annihilating its entire actual base affine tangent. It decomposes into word components:
* at its own word v, N_(i,v) is the true AB-owner normal inside Q_v, dimension d_v on CP0773 generic open;
* at a neighboring word w~v, N_(i,w) is Q_w∩ann(x_i), where x_i is its actual AB radial; a generic true hyperplane since pure AB radials span A⊗B and the x_i in other words vary independently of Q_w;
* at a distant word, N_(i,w)=Q_w unrestricted.
Indeed an AB derivative remains in the owner word and any actual extra-factor derivative contributes exactly that owner's simple AB radial in each neighboring word along the varied physical factor. No differentiation in two factors at once is inserted. This literal decomposition uses only original factor tangent arms.

Take any rank-h_global matrix G of size r×h_global with no coordinate e_i in im G. Its physical C quotient is ℂ^r/im G, dim c; give each owner its actual last coordinate vector z_i realized by the class of e_i, nonzero, spanning. As in CP0773, a conormal of the full true tensor tangents is equivalently a linear map F:C→Qspace satisfying F(z_i)∈N_i. This is equivalent to an owner tuple u_i∈N_i annihilating all G relations:
    Ψ_G: ⊕_i N_i → Qspace⊗ℂ^h_global,   (u_i)↦Σ_i u_i⊗G_i.
The normal dimension equals dim ker Ψ_G. The displayed weighted map itself decomposes over words because each N_i decomposes. In fixed word w, domain size
    r_w d + I_w(q−1)+o_w q,
target h_global q. Their difference equals G_w by q−d=a+B−2 and h_global=r−c. We will prove the map in this word attains the smaller of these dimensions on a nonempty open of the WHOLE actual AB labels and G parameters.

## 3. Perfect hyperplane packets remove the large incoming cost
For the fixed word, use o_w distinct channel directions of ℂ^h_global, each owned by one unrestricted distant owner alone. Each such component is an isomorphism Q_w→Q_w, using all its domain and target independent dimensions.

Partition the I_w neighboring owners into b_w disjoint groups each of q and a remainder of R_w. For one full group, their Q_w-restricted actual radial linear functionals are independent on a nonempty open. This follows since conditional on own word's AB tuple, each neighbor AB radial is independently variable actual pure AB, whose evaluations span Q_w*. Thus a generic q-tuple is independent. All packet rank opens are on the same actual labels; finite intersection is nonempty. The q hyperplanes N_i in this packet therefore have zero total intersection.

Give each such packet q−1 private Gale channels, using q row vectors in ℂ^(q−1) of rank q−1 with their unique linear relation having all coefficients nonzero (e.g. the q−1 coordinate rows and their all-ones sum). The map from its q actual hyperplanes to Q_w⊗ℂ^(q−1) has kernel identified with tuples u_i=λ_i u in a common u∈∩ N_i, by comparing each coordinate of Q_w with the unique channel-row relation. This intersection is zero. Domain q(q−1) and target (q−1)q equal, hence this packet gives an actual independent perfect isomorphism. Each of the b_w packets uses distinct channels and owners. These packets save b_w channel dimensions relative to assigning each neighbor an exclusive channel. Give each of the remaining R_w neighbor hyperplanes its own private channel, making an injective component of codimension1.

The remaining available core channels count is exactly
    h_global−o_w−b_w(q−1)−R_w
      = r_w−c+b_w = h_w,
because I_w=q b_w+R_w. Thus the core groups satisfy the precise local CP0773 arithmetic in §1 rather than the impossible unadjusted near-critical h0=r_w−c. Assign the r_w own AB owners to s_w groups of n+1 (surplus, kernel k) and h_w−s_w groups of n (deficit, cokernel δ), since r_w=h_w n+s_w. First give each group its own pure coordinate channel. The CP0773 actual local pair and pure group rank opens hold on the true own AB tuple under (G).

## 4. NEW actual control from a surplus kernel into a neighbor's hyperplane cokernel
Fix any surplus group of n+1 own AB owners in the word, and one remaining neighbor-owner actual radial x in a different word. Write K for the surplus relation kernel, dim k. Its pair control into a core deficit group's δ-dimensional quotient is already the exact onto Hom statement of CP0773 §5. We also need an exact new onto map
    ℂ^(n+1) → Hom(K,ℂ),
    (λ_i) ↦ [(u_i) ↦ Σ_i λ_i u_i(x)] ,
where x is true pure AB radial of the neighbor and Q_w/(Q_w∩ann(x)) is identified with ℂ by evaluation at x.

Proof of a nonempty rank-open for this scalar-target control. Use the actual CP0773 surplus cycle specialization of §§2–3 in the same physical AB chart (with a chosen auxiliary actual deficit group of n owners, available since h_w−s_w>0, so all CP0773 reserve/saturation gates apply). It produces k independent surplus circuit modes supported on disjoint sets of singleton deficit coordinates in B, and δ private owner labels per mode with nonzero coefficient on their simple singleton vectors and no component in any other circuit mode. Here δ≥1, so for each circuit choose a single private owner of that mode. At the normalized pole limit, choose x=α⊗β in A⊗B, with β supported on singleton deficit-coordinate directions and all used coordinates of β nonzero; choose α generic nonzero evaluation on every selected singleton normal line. This is one genuine pure AB radial, and no limiting zero/infinite ordinary λ coordinate is read by this functional since β has no ordinary-coordinate coefficient. Each chosen private simple vector supported in one singleton therefore evaluates nonzero, while its owner's coefficient vanishes on every OTHER circuit by private owner property. The k corresponding independent λ_i controls thus span all linear forms on K. The same actual chart basis/pole-minor continuity of CP0773 (kernel and quotient bases regular after chart normalization on nonzero pivots) preserves this scalar transfer rank at finite nonzero physical tilt. The normalized control calculation does not require any pure x variation dependent on another owner's B-factor: x comes from a different word, a genuinely independently variable AB radial label. It is nonzero on Q_w by the displayed nonzero evaluation, so that neighbor hyperplane has dimension q−1 there. Therefore the literal control rank is a nonempty algebraic open of the true own AB labels and this actual neighbor AB label. This proof uses the private circuits of CP0773 and does not infer arbitrary scalar control from generic subspace dimensions alone.

For every actual surplus group and every remaining actual neighbor hyperplane target, this proof gives a nonempty rank-open on the SAME physical AB-owner product, via permutation of labels. All actual core-deficit pair Hom opens from CP0773 also hold on this physical product. Intersect them along with all pure group and packet rank opens. Now the one common AB configuration for the fixed word supports arbitrary Hom control from EACH surplus K into EACH core deficit cokernel (dimension δ) AND EACH neighbor hyperplane cokernel (dimension1).

## 5. Whole true local transfer and global common actual Gale matrix
Within this fixed word's specialized G, allow each surplus-owner Gale row extra independent coefficients in every core-deficit channel and every remainder-neighbor channel. All these control coefficients are disjoint per source/target pair. Leave full packets, distant channels and own pure assignments otherwise unchanged; no reverse couplings. Ordering already full/surplus channels first and all deficient channels second gives a block-triangular matrix. Its surjective diagonal components include distant Q isomorphisms, incoming perfect packet isomorphisms, and the true core surplus maps. Its injective diagonal components are core deficit maps and isolated remaining neighbor hyperplanes. The only kernels are ⊕K of the core surplus groups; the only cokernels are core deficit δ spaces and R_w scalar hyperplanes. CP0773 pair Hom and §4 scalar Hom onto maps, independently controlled, realize ANY linear map from that entire actual joint kernel to the entire actual joint cokernel. Choose maximum rank. Block elimination as in CP0773 gives exactly min(domain,target) for the fixed word. Incoming perfect packets, true pure AB evals, and added actual Gale rows are all finite (no projected tensor treated as arbitrary independent).

Hence for EACH word, maximal component rank is a nonempty open on the full actual physical mark product AND the r×h_global Gale parameter space. IMPORTANT: we do not try to assign the same specialized channel ownership for every word. We only need and have a nonempty algebraic rank-open for each word separately, including all necessary actual dimension/pivot charts. These opens are on one irreducible product, so their finite intersection is nonempty. Any specialized G used for one word might have a row deletion rank drop; it served solely to exhibit nonemptiness of a component-rank open. Before actually realizing physical C labels, intersect also with the generic G open that every one-row deletion has rank h_global (nonempty since r>h_global, e.g. fullspark Vandermonde rows). This ensures rank G=h_global and every actual last-factor quotient z_i is nonzero. Other word dimension opens and actual AB radial independence are nonempty and can likewise intersect. The result is a SINGLE common tuple of physical AB marks and ONE common actual Gale G, giving true conormal dimension Σ max(0,G_w) and hence the theorem. No independent artificial Gale coefficients varying by word in the final witness.

## 6. Explicit genuine near-critical examples; one nonperfect family instance all ranks
Example A: format (5,19,73,2,2,2,2) has P=16,H=4, uniform r_w=70. AB parameters v=6,d=3,B0=13,q=25,n=8,δ=1,U=4,V=4,w0=1,k=2,t=1,e=1,J=9. True gates: 9≤12, B0−J=4>3 and a=5, B0−J=4≥U, V=4≥δk+e=3, v−kt=4≥3,d=3≤v−δ=5,v≥2δ. I=280=11·25+5, h_w=70−73+11=8 and s_w=70−8·8=6, strict mixed. Core surplus kernel 6·2=12, core deficits 2·1=2 and remaining neighbor hyperplanes 5; fully transferred leaving conormal G_w=5. Thus actual r=1120 affine tangents independent, with full gap P G_w=80 <D_total=99, exactly the lower adjacent critical rank. No upper-adjacent claim for this seven-factor shape.

Example B: format (5,25,91,3) has P=3,H=2, uniform r_w=94. AB v=6,d=3,B0=19,q=31,n=10,δ=1,U=6,V=4,w0=1,k=2,t=1,e=1,J=9. Gates: 9≤18, B0−J=10>3, a=5 and 10≥6, V=4≥3,v−kt=4≥3,d≤5,v≥2. I=188=6·31+2, h_w=94−91+6=9, s_w=94−9·10=4. Core surplus kernel 8, core deficit5, residual incoming hyperplanes2, leaving conormal G_w=1. Thus actual lower r=282 independent, ambient=34125 and actual affine tangent dimension=121, gap3<121.

For Example B the upper adjacent r=283 also spans by an additional true elementary arm argument, not an inference from the lower. There is only one actual extra physical factor of dim 3. The achieved full conormal for uniform lower splits into three one-dimensional word pieces by §5, each a nonzero covector on the genuine ABC core. Choose one common actual pure ABC tensor outside all three annihilator hyperplanes (nonempty intersection of opens because actual pure ABC tensors span their ambient). Add a new actual full mark using those ABC labels and any extra-factor coordinate word. Its true extra-factor arm spans that pure ABC tensor tensored with the whole 3-dimensional extra factor, i.e. supplies such a vector separately in each of the three physical words. It therefore annihilates all remaining one-dimensional conormal directions and fills exactly. Thus both genuine adjacent ranks and every ordinary rank of this explicit nonperfect four-factor format follow, without invoking a three/four-factor rank classification. This elementary completion also applies to any instance of the single-actual-extra case of the theorem with uniform G_w=1 and P G_w<D_total, not arbitrary shapes or multiple extra factors.

## Residual precise scope
The theorem treats the actual arbitrary physical extra product, neighbor hyperplane packet sharing, core mixed-sign channel repair from CP0773 and new scalar targets. Local CP0773 gates remain, in particular v−a+2>0 and private-mode reserve and Rado capacities; the adjusted mixed interval h_w,s_w is required. Word-to-word mixed G_w signs or arbitrary r not fitting component common-sign allocations require actual motions of extra-factor labels, not further local channel swaps, because the present true Qspace splits by words. No assertion every adjacent rank can be brought into this format; Example B is a concrete both-critical exception using its true extra-arm unit condition. No full AOP or Lean claim.

## Local literal normal/Gale finite-field replay
Executed Python 3 with NumPy 2.3.5 using only exact modular integer elimination (GF1009), exit 0. Generates literal independent AB owner labels, true Qspace kernels and every owner normal, 280 or 188 true neighbor radials; checks every perfect packet's q functionals independent; checks EACH remaining core-deficit and neighbor-hyperplane Hom-control rank on the SAME actual AB/neighbor tuple, solves explicit private added Gale coefficients to realize a maximal transfer, and rebuilds the reduced weighted normal matrices, verifying ranks 325/330-column and 341/342-column. Distant Q and perfect packets are verified analytically by the explicit direct-isomorphism argument, with their packet radial rank replayed. This finite replay certifies the stated bounded WORD-LOCAL ranks (nonzero modular minors lift on rational charts) and is not a global full-word computational witness; the proof above supplies simultaneous global open intersection. Input factor labels and coefficients reproducible from fixed seeds. Script SHA256 e7b14caba38db61df09908b8e61ae519a92ed9e94059a3af5a9e859f50e6d664.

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
def example(a,B,c,ex,r,seed):
    P=int(np.prod(ex));H=sum(x-1 for x in ex)
    v=(a-1)*B-r;d=v-a+2;q=a*B-r;n,delta=divmod(q,d);k=d-delta
    B0=B-v;U,w=divmod(B0,d);V=n-U;t=(delta+1)//2;e=delta%2;J=2*V+1
    assert J<=U*d and B0-J>d and (2*n+1<=B0 or (a>=5 and B0-J>=U))
    assert V>=delta*k+e and v-k*t>=d and d<=v-delta and v>=2*delta
    I=H*r;pack,R=divmod(I,q);hc=r-c+pack;s=r-hc*n
    assert 0<s<hc
    g=a*B*c-r*(a+B+c+H-2)
    assert s*k-((hc-s)*delta+R)==g
    source=Source(seed)
    own=[(source.v(a),source.v(B)) for _ in range(r)]
    rad=np.array([outer(x,y) for x,y in own])
    Q=ker(rad)
    assert Q.shape==(a*B,q)
    norms=[]
    for x,y in own:
        arms=np.array([outer(z,y) for z in np.eye(a,dtype=np.int64)]+[outer(x,z) for z in np.eye(B,dtype=np.int64)])
        N=ker(arms@Q%MOD)
        assert N.shape==(q,d)
        norms.append(N)
    nei=[outer(source.v(a),source.v(B))@Q%MOD for _ in range(I)]
    for j in range(pack):assert rank(np.array(nei[j*q:(j+1)*q]))==q
    nei=nei[pack*q:]
    assert len(nei)==R
    groups=[];at=0
    for k0 in range(hc):
        length=n+(k0<s)
        ids=list(range(at,at+length));at+=length
        groups.append(ids)
    assert at==r
    high=[];low=[]
    for j,ids in enumerate(groups):
        M=np.column_stack([norms[i] for i in ids])
        if j<s:
            K=ker(M);assert K.shape==(len(ids)*d,k)
            high.append((j,ids,K))
        else:
            C=ker(M.T).T;assert C.shape==(delta,q)
            low.append((j,C))
    for j,row in enumerate(nei):low.append((hc+j,row.reshape(1,-1)))
    Hdim=s*k;Edim=(hc-s)*delta+R
    desired=np.zeros((Edim,Hdim),dtype=np.int64)
    for j in range(min(Hdim,Edim)):desired[j,j]=1
    G=np.zeros((r,hc+R),dtype=np.int64)
    for j,ids in enumerate(groups):G[ids,j]=1
    u=0
    for j,C in low:
        width=C.shape[0]
        for idx,(i,ids,K) in enumerate(high):
            effects=[]
            for h,owner in enumerate(ids):
                z=norms[owner]@K[h*d:(h+1)*d]%MOD
                effects.append((C@z%MOD).reshape(-1))
            A=np.column_stack(effects)
            assert rank(A)==width*k
            lam=solve(A,desired[u:u+width,idx*k:(idx+1)*k].reshape(-1))
            G[ids,j]=lam
        u+=width
    cols=[]
    for i in range(r):
        N=norms[i]
        cols += [np.concatenate([G[i,j]*N[:,k0]%MOD for j in range(hc+R)]) for k0 in range(d)]
    for j,row in enumerate(nei):
        N=ker(row.reshape(1,-1));assert N.shape==(q,q-1)
        for z in N.T:
            col=np.zeros(q*(hc+R),dtype=np.int64);col[(hc+j)*q:(hc+j+1)*q]=z
            cols.append(col)
    reduced=np.column_stack(cols)
    wanted=min(reduced.shape)
    actual=rank(reduced)
    assert actual==wanted and reduced.shape[1]-actual==max(0,g)
    print("PASS",a,B,c,ex,"seed",seed,"r_word",r,"q",q,"d",d,
          "pack",pack,"R",R,"h_core",hc,"s",s,"pair-controls",len(high)*len(low),
          "transfer",min(Hdim,Edim),"reduced",reduced.shape,"rank",actual,"G_word",g)
example(5,19,73,(2,2,2,2),70,202701014)
example(5,25,91,(3,),94,202701015)
```

```
e7b14caba38db61df09908b8e61ae519a92ed9e94059a3af5a9e859f50e6d664  -
PASS 5 19 73 (2, 2, 2, 2) seed 202701014 r_word 70 q 25 d 3 pack 11 R 5 h_core 8 s 6 pair-controls 42 transfer 7 reduced (325, 330) rank 325 G_word 5
PASS 5 25 91 (3,) seed 202701015 r_word 94 q 31 d 3 pack 6 R 2 h_core 9 s 4 pair-controls 28 transfer 7 reduced (341, 342) rank 341 G_word 1
```
