# Arbitrary-order true radial-row transfer through intermediate Segre tangent quotient, with actual receiver-fiber rank measurement

Generalizes 3-factor tight radial transfer (source AOP-TrueRadialRowTightLossTransfer-Artifact-20270101.md SHA256 a3c0e145116287be60818c240e3e69ef5f1fc0e207901d383d5097480bcb5450) by replacing the grouped intermediate-factor arm with its ACTUAL Segre tangent, not the full tensor product. Can repair prescribed fixed marked profiles whenever the real source and receiver conditions hold. Consumes arbitrary-order exact high row Hamming evaluator source AOP-HighOrderPureHammingRowExact-Artifact-20270101.md SHA256 36bcbe3ffce0d5d8881b5e12710826ced2807443e0b01ff8897e5de118a0a806 for the explicit two-child evaluation and family. This is paper-level actual marked rank work, not all-ordinary AOP or Lean.

## 1. Arbitrary-order genuine transfer lemma

Physical parent vector format (d+a_R,b_1,…,b_k,C) with A split as A_D⊕A_R, d≥2,a_R≥1. Intermediate core W=⊗_i B_i of dimension M=∏ b_i, each pure y has actual affine Segre tangent T_yW dimension τ=1+L, L=Σ(b_i−1). Last factor Z dim C. At each ordinary owner l physical point is x_l⊗y_l⊗z_l with y_l actual intermediate pure product, and actual full tangent arms A⊗y_l⊗z_l, x_l⊗T_{y_l}W⊗z_l, x_l⊗y_l⊗Z, and no fictitious full W direction. Each C-direction auxiliary supplies x_i⊗y_i⊗Z. Other marked directions, if present, remain their true full physical fibers and may be retained unused for this source relation.

Split all ordinary and non-A auxiliary owners to donor or receiver actual split-side vectors x_i. Shared S⊂W⊗Z consists of all ordinary pure core y_i⊗z_i plus all global A-aux pure core labels, so full true radial A⊗S is fixed. The C-aux labels do NOT supply such radials. Let donor t≥1 ordinary, w C-aux, m=t+w. Assume
    P=dM−τ,    m−1≥P,    t−1<P.
Put
    s=min(d−1,P−(t−1)).
Fix a donor ordinary l. At receiver, let Q denote actual true receiver cokernel (equivalently after quotient by A_R⊗S), and
    D_R=dim image(A_R⊗W⊗z_l → Q).
This whole fiber used for measuring the output rank, NOT supplied to parent as a fake auxiliary or tangent. Assume D_R≥j on the generic actual common tuple, j≥1, j≤s.

Then physical movements of j genuine donor C-aux split vectors into receiver directions improve combined true local affine rank by at least j. If local ranks and actual parent upper bound require mixed repair ≤j, this closes that gap. If donor/receiver ranks are not actual expected, only the improvement relative to true local ranks is claimed. Same principle under permuting true axes.

### Coefficient rank, actual projected row space

Condition on chosen ordinary l's true x_l,y_l. In A_D⊗W quotient by E_l=x_l⊗T_{y_l}W, dimension τ, the remaining ambient V has dimension P. That E_l includes x_l⊗y_l. Other t−1 ordinary row products x_i⊗y_i project generically independently, because their physically free pure product variables span the whole original ambient, hence can successively span any quotient. Write T for their actual span, dim t−1. The image D of A_D⊗y_l in V has dimension d−1, because its intersection before quotient with E_l is exactly x_l⊗y_l (fixed first factor x_l, and y_l∈T_{y_l}W). Project the same t−1 ordinary row products further to V/D; their true projected span generically has dim min(t−1,P−(d−1)), again pure-product span witness conditioned on x_l,y_l. Finite nonempty rank-open conditions intersect. It follows
    dim(D/(D∩T))=(d−1)−max(0,t−1−(P−(d−1)))=min(d−1,P−(t−1))=s.
No independent Grassmannian positions assumed, just actual independent pure labels' projected span rank.

There are at least L0=P−(t−1)>0 actual C-auxiliary row owners since w=m−t≥P+1−t. Fix L0 of these labels. Their true projected x_i⊗y_i complete basis of V/T generically, by the same pure-product generic rank argument; these are never inserted as arbitrary rows. Coordinate forms λ_i on D of the image in this basis have combined rank s. By symmetry among the selected C-aux labels, any fixed j≤s of those coefficient rows λ_i can be independent on a nonempty open: existence of some independent row subset follows rank s, permuting actual Caux labels transports to any prescribed subset. This uses only their free true x_i,y_i variables, and preserves other row labels and common S. All coefficient conditions rank-open on the projected basis and tangent charts. The generic projection rank witness is valid even with arbitrary additional marked direction labels retained, since they do not constrain their freely variable physical data.

### True lifting and raw relation

For a vector alpha∈D lift to a∈A_D representing a⊗y_l in the quotient. Expand its image in the actual projected basis (other ordinary and chosen Caux rows). Lifting back gives exact difference
    a⊗y_l − Σ_{ordinary i≠l} c_i(alpha) x_i⊗y_i
             − Σ_{selected Caux i} λ_i(alpha) x_i⊗y_i ∈ x_l⊗T_{y_l}W.
This is the key replacement of the 3-factor version: the residual is in the TRUE tangent T_{y_l}W, not a vector generic in W. Write it as x_l⊗β(alpha), β(alpha)∈T_{y_l}W, linearly in alpha. Tensor with z_l. The left belongs to chosen ordinary l's full A radial; the x_l⊗β(alpha)⊗z_l belongs to the SAME ordinary l's actual sum of intermediate-axis tangent arms; other ordinary rows and Caux rows times z_l belong to their literal full Z-direction arms. Thus we have a true RAW relation. After quotient by fixed A_D⊗S, the left radial vanishes and the right terms give a genuine donor kernel relation with Caux components λ_i(alpha)[y_i⊗z_l]. No replacement of B_i geometry by independent grouped coordinates, no additional radial label. Choosing a linear section of D from A_D gives these relations as a linear map D→ker of actual donor reduced-column map.

### Actual receiver probes and gain

Condition on receiver geometry, including ALL shared S and the SAME ordinary z_l. Before motion donor Caux y_i are independent genuine intermediate pure products not occurring in receiver owner list or S. As these products and receiver displacements a_i∈A_R vary, a_i⊗y_i⊗z_l span the whole indicated fiber A_R⊗W⊗z_l. Its true image dimension D_R≥j implies j independent such projected probes v_i can be chosen. Therefore independence for the fixed j selected labels is a nonempty open of their physical factor and displacement data on the receiver rank chart. It intersects the nonempty source coefficient-rank open and actual local rank charts on the SAME irreducible physical owner/displacement parameter product. No assertion that ordinary y_l,z_l independent of S, or that physical coefficients and probes are free independent matrices. On one common tuple, both λ_i and v_i are independent.

Move ONLY the j selected donor Caux split vectors x_i→x_i+ε a_i. Their true full Z-fibers change linearly; shared A⊗S unchanged. On the actual kernel relations above the receiver quotient image is exactly Σ_i λ_i(alpha) v_i, rank j by both independent sets. Modulo fixed A⊗S the physical column map is triangular [J_D 0; ε B_move J_R]; for ε≠0 rank increment over two actual local ranks equals rank(π_Q B_move|ker J_D) by eliminating first-component image and taking quotient by im J_R. Thus gain≥j. This gives real actual parent rank minor under the permitted physical moves, hence generic rank lower, with true upper if attained. Other owner arms remain unchanged. No little-o or unverified higher-order transfer.

## 2. Genuine receiver measurement via quotient of last axis

This gives a general way to calculate D_R for any receiver family stable under reducing the actual last factor C by one. The designated donor ordinary l appears in receiver exactly as one shared A_R-direction pure auxiliary at core y_l⊗z_l (u_R≥1). Add the whole subspace A_R⊗W⊗z_l **for rank measurement only**, and quotient by it. The quotient is the actual tensor space A_R⊗W⊗(Z/<z_l>), of last dimension C−1. The chosen shared radial projects zero; all other actual owners project to genuine owners of original directions in this smaller tensor space, with each remaining z_i generically freely variable in Z/<z_l> conditional on actual z_l (ordinary z_i nonzero after projection when C−1≥1). All other pure factors remain their original genuine variables. In particular a full Z auxiliary projects to genuine full quotient-Z fiber. Its local direction type is unchanged. Thus generic rank of augmented receiver is dim added fiber + exact generic rank of same local marked profile in dimension C−1 with u_R decreased by one. This is NOT a parent move involving that whole fiber; it is the legitimate dimension of the probe image. The quotient genericity follows directly from free genuine remaining factor variables (independent of selected z_l), not nominal rematching. Rank opens of original receiver and its actual quotient projective data intersect on the same product. For C=1 the quotient zero tensor space gives augmented full ambient trivially.

In particular, suppose receiver has only A_R and Z-direction aux and known exact high row Hamming rank from source SHA36bcbe3f... at original format (a_R,b_i...,C), with t_R ordinary,u_R≥1 A_R aux,w_R Z aux, and its required high threshold/ordinary placement gate holds. Write r_R=(a_R M−(t_R+w_R))_+, h_R=min(a_R,r_R), q_R=(C−t_R)_+. True original corank
    gamma=(r_R q_R−h_R u_R)_+.
If q_R=0 or r_R=0, receiver full and D_R=0. Otherwise original and reduced-C profile have SAME high row and actual Hamming placement conditions (they depend on t_R,w_R,a_R,b_i, not on u or C). Reduced corank
    gamma'=(r_R (q_R−1)−h_R(u_R−1))_+.
If C=1 then t_R=0,q_R=1, gamma'=0 indeed. Therefore the genuine probe rank is
    D_R=gamma−gamma'=min(gamma,r_R−h_R).
Now both source coefficient bound and receiver exact fiber bound are available on fixed prescribed high profiles. The true physical transfer condition is j≤min(s,gamma,r_R−h_R); if needed loss is within that and true local ranks known, this repairs it. This conditional use does not presume either local rank expected, and for r_R≤a_R the measured D_R=0 is actual obstruction for this particular fiber mechanism, not proof of parent defect. Other exact receiver evaluators stable under the true C quotient can similarly measure D_R without fake independent subspaces.

A second simpler exact receiver gate: width1, no ordinary owners, only v true Z-aux and u_R pure A radials in B'⊗Z. Actual v freely variable pure row labels y_i span Y dimension min(v,M); their full Z fibers give Y⊗Z. Mod that, remaining u_R true pure radial products span up to ambient by original product span witness (conditional on Y). Generic rank = C min(v,M)+min(u_R,C(M−v)_+). For chosen one A radial z_l (u_R≥1), quotient last axis exactly as above; if Q=C(M−v)−u_R>0, v<M and
    D_R = min(M−v−1,Q).
Indeed corank after quotient = ((C−1)(M−v)−(u_R−1))_+, hence difference. No generic grouped-core owner freedom required; projected pure products span the quotient.

## 3. Explicit actual arbitrary-order marked family, all v under a simple gate

Let d≥2, C≥2, arbitrary k≥1, b_i≥2, M=∏ b_i, L=Σ(b_i−1)≥d, assume d divides L(C−1). Define
    u=L(C−1)/d,   w=dM−L−1.
Consider parent dimensions (d+1,b_1,…,b_k,C), actual t=1 ordinary, u A auxiliaries, w+v Z auxiliaries, and zero other auxiliaries, v≥0 arbitrary (temporarily choose split distribution w donor and v receiver, no additional marked type). Nominal tangent/auxiliary affine upper count
    Raw=d+L+C+(d+1)u+C(w+v).
If v≥M or Q=(M−v)C−u−1≤0, or if Q>0 and
    min(d−1,Q)≤M−v−1,
then exact generic rank is min(ambient=(d+1)MC,Raw). In particular the whole family ALL v≥0 is exact whenever L≥d² (still with the listed divisibility and positivity), because for v<M set ell=M−v. If ell≥d the inequality automatic; if ell<d and Q>0, u≥d(C−1)≥ell(C−1) implies Q≤ell−1. This covers arbitrary number of core axes and many independently prescribed dimensions, but does NOT assert all marked/ordinary profiles.

Proof: split A donor d, receiver width1, one ordinary and w Zaux donor, v Zaux receiver, u global Aaux cross. Local donor t=1,w, local u common A aux; rank evaluator high threshold m=t+w=dM−L, r=L, q=C−1, h=d because L≥d, u=L(C−1)/d. Its combinatorial actual placement gate holds (t=1≤d). Hence true donor full rank dMC. Raw count of donor equals d+L+C−1+du+Cw=dMC+d−1, so actual raw excess κ=d−1. Shared q_core=u+1 independent generic pure marks; if needed, nominal reduced U dimensions are valid since BC in 3-factor is now MC, H=MC−u−1 ≥(MC+M+C−3)/2≥M+C−2≥L+C−1, C. (L≤M−1 follows expanding the product). Actual core pure avoidance proves individual reduced ranks as usual. 

Receiver width1 has no ordinary, u+1 shared A radials, v Zaux, true rank measured by §2. If full no repair. If Q>0, receiver rank equals its raw u+1+Cv and actual receiving fiber rank D_R=min(M−v−1,Q). General source gate §1 with τ=L+1, P=dM−L−1=w, m−1=w, t−1=0<P, gives s=d−1 (P≥d−1 because M≥L+1 and d≥2). Choose j=min(d−1,Q)≤D_R by hypothesis. Actual gain j. Since parent's Raw is sum of child nominal raw counts, parent deficiency beyond local ranks is precisely this minimum, and exact expected rank min(Raw,(d+1)MC) follows. If Q≤0 joint local full, parent full. No claim that a nonqualifying v is deficient.

Perfect subfamily: choose L=d², for example any k≤d² and b_i≥2 with Σ(b_i−1)=d² (such choices exist for any fixed number k by choosing d large enough). Then u=d(C−1) integer, choose v=M−d≥0. Q=dC−d(C−1)−1=d−1, D_R=d−1, κ=d−1. Thus Raw=ambient and exact actual mixed gain d−1 yields perfect marked rank for any such dimensions, any C≥2. No requirement each b_i≥d+1; the actual Hamming pure block proof allows arbitrary b_i≥2. Small 4-factor example (3,3,3,2), d=2,B'=(3,3),L=4,M=9, C=2,u=2,w=13,v=7, t=1: nominal raw8+3·2+20·2=54 perfect ambient. Donor width2 full36 with κ1, receiver width1 rank17 with gap1, actual donor moved Z fiber can repair exact54. This family demonstrates genuine mixed rank1 in order4 and arbitrary larger loss in arbitrary order, not a new all-ranks ordinary theorem.

## 4. Exact GF1009 independent physical witness replay for the small 4-factor perfect instance

The following replay gives both actual initial split and actual moved columns at a new genuine physical tuple, with all old columns unchanged except one donor Z-aux split vector. Actual 54×57 raw column matrix rank53 before movement, 54 after moving owner 1 from first factor vector (1,871,0) to (1,871,1). No grouped W vector chosen; all pure factors actual. This independent finite example sanity-checks the relation mechanism, not replaces the symbolic general proof.

```python
#!/usr/bin/env python3
# Physical perfect high-order mixed instance; actual marked factor vectors only.
from itertools import product
from hashlib import sha256
p=1009
dims=(3,3,3,2)
seed=20270101
def val():
 global seed
 seed=(1664525*seed+1013904223)%2**32
 return 1+seed%1008
def vec(n):
 return [1]+[val() for _ in range(n-1)]
def basis(n,i):
 return [int(j==i) for j in range(n)]
marks=[]
# true donor ordinary then 13 donor C aux, 7 receiver C aux, 2 global A aux
marks.append((-1,[vec(2)+[0],vec(3),vec(3),vec(2)]))
for _ in range(13):
 marks.append((3,[vec(2)+[0],vec(3),vec(3),vec(2)]))
for _ in range(7):
 marks.append((3,[[0,0,1],vec(3),vec(3),vec(2)]))
for _ in range(2):
 marks.append((0,[basis(3,0),vec(3),vec(3),vec(2)]))
def matrix(move):
 cols=[]
 for owner,(kind,base) in enumerate(marks):
  mark=[v[:] for v in base]
  if owner==move:
   assert 1<=owner<=13
   mark[0][2]=1
  for i in (range(len(dims)) if kind<0 else [kind]):
   for k in range(dims[i]):
    v=mark[:];v[i]=basis(dims[i],k)
    col=[]
    for idx in product(*[range(a) for a in dims]):
     a=1
     for j,s in enumerate(idx):a=a*v[j][s]%p
     col.append(a)
    cols.append(col)
 M=[list(row) for row in zip(*cols)]
 return M
def rank(M):
 A=[r[:] for r in M]
 r=0
 for j in range(len(A[0])):
  i=next((i for i in range(r,len(A)) if A[i][j]%p),None)
  if i is None:continue
  A[r],A[i]=A[i],A[r]
  c=pow(A[r][j],-1,p)
  A[r]=[x*c%p for x in A[r]]
  for i in range(r+1,len(A)):
   c=A[i][j]
   if c:A[i]=[(x-c*y)%p for x,y in zip(A[i],A[r])]
  r+=1
 return r
def digest(M):
 return sha256(('\n'.join(' '.join(map(str,row)) for row in M)+'\n').encode()).hexdigest()
M=matrix(-1)
assert rank(M)==53
print('actual initial shape',len(M),len(M[0]),'rank',rank(M),'sha256',digest(M))
for owner in range(1,14):
 N=matrix(owner)
 if rank(N)==54:
  print('single moving true donor Caux owner',owner,'split vector',marks[owner][1][0],'→',marks[owner][1][0][:2]+[1])
  print('actual moved rank',rank(N),'sha256',digest(N))
  break
else: raise AssertionError('no mover')
print('actual owners (kind, factors):')
for i,m in enumerate(marks):
 print(i,m)
print('PASS')
```

Actual Python stdin rc=0:
```text
actual initial shape 54 57 rank 53 sha256 04b35b8c9d3d737b3cfee5a7dd3fd92a817d37ec385fefe39f51e44b7feaed21
single moving true donor Caux owner 1 split vector [1, 871, 0] → [1, 871, 1]
actual moved rank 54 sha256 453b15208c95260cd61a7c965e6b3812f91876f54684710e2835069ebfbefd2d
actual owners (kind, factors):
0 (-1, [[1, 465, 0], [1, 784, 131], [1, 186, 853], [1, 404]])
1 (3, [[1, 871, 0], [1, 94, 585], [1, 712, 555], [1, 786]])
2 (3, [[1, 797, 0], [1, 412, 351], [1, 438, 609], [1, 992]])
3 (3, [[1, 691, 0], [1, 666, 629], [1, 180, 455], [1, 654]])
4 (3, [[1, 809, 0], [1, 632, 411], [1, 2, 637], [1, 108]])
5 (3, [[1, 31, 0], [1, 102, 289], [1, 384, 435], [1, 234]])
6 (3, [[1, 453, 0], [1, 52, 679], [1, 174, 409], [1, 40]])
7 (3, [[1, 539, 0], [1, 370, 13], [1, 188, 607], [1, 502]])
8 (3, [[1, 177, 0], [1, 256, 979], [1, 730, 133], [1, 916]])
9 (3, [[1, 983, 0], [1, 286, 313], [1, 888, 859], [1, 786]])
10 (3, [[1, 109, 0], [1, 236, 959], [1, 70, 833], [1, 576]])
11 (3, [[1, 723, 0], [1, 154, 437], [1, 228, 935], [1, 94]])
12 (3, [[1, 489, 0], [1, 904, 827], [1, 770, 589], [1, 172]])
13 (3, [[1, 719, 0], [1, 326, 529], [1, 480, 355], [1, 346]])
14 (3, [[0, 0, 1], [1, 373, 52], [1, 967, 862], [1, 281]])
15 (3, [[0, 0, 1], [1, 136, 395], [1, 114, 909], [1, 12]])
16 (3, [[0, 0, 1], [1, 479, 982], [1, 81, 816], [1, 531]])
17 (3, [[0, 0, 1], [1, 586, 821], [1, 68, 807], [1, 846]])
18 (3, [[0, 0, 1], [1, 761, 744], [1, 715, 770], [1, 413]])
19 (3, [[0, 0, 1], [1, 396, 719], [1, 582, 193], [1, 896]])
20 (3, [[0, 0, 1], [1, 307, 506], [1, 53, 820], [1, 935]])
21 (0, [[1, 0, 0], [1, 494, 761], [1, 696, 75], [1, 210]])
22 (0, [[1, 0, 0], [1, 429, 348], [1, 271, 182], [1, 1]])
PASS
```

Scope restriction: generic row threshold, actual output-fiber image rank, independent true owner variables, and actual child rank checks must be used at each node. No arbitrary small mixed loss repair universally proved, no assumption grouped-factor tangent, no extrapolation of this finite replay to other profiles. The combination with source high-row evaluator is a general fixed-profile conditional repair and broad actual marked family; H3/Lean unaffected.
