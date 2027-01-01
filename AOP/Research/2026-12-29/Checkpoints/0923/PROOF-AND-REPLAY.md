# Multi-ordinary actual radial transfer with exact receiver flag and relaxed source count

Separate amendment to accepted source arbitrary-order radial transfer (CP0917 / f9e5d982f8b583c27f0d734ee00ed3ffe973e1852b4b8e6904b219e85b97a3d5) and actual high row terminal evaluator (CP0915 / 36bcbe3ffce0d5d8881b5e12710826ced2807443e0b01ff8897e5de118a0a806). Two strengthenings: exact coefficient rank for reachable part even below previous high threshold; simultaneous repairs for several distinct ordinary labels by ONE COMMON set of chosen actual C-direction auxiliary movers, using full receiving-fiber flag rather than spurious free coefficient independence. Works for prescribed arbitrary order/profile when listed true conditions met. Paper theorem, no full AOP/Lean claim.

## 1. Setup retained, source coefficient rank without prior full-row assumption

Use actual split A=A_D⊕A_R, d=dim A_D≥2, physical intermediate Segre product W=⊗_j B_j with M=∏ b_j, L=Σ(b_j−1), true affine tangent T_yW of dimension τ=L+1, last factor Z dim C. All ordinary and all A-aux pure core labels supply actual shared S⊂W⊗Z and fixed A⊗S. All C-direction auxiliary owner rows x_i⊗y_i⊗Z use genuine pure y_i in W; they do not put extra pure labels in S. Other genuine marked directions, if any, unchanged. Donor has t≥1 ordinary, w C-direction auxiliary owners, m=t+w. Fix one ordinary l with actual x_l,y_l,z_l. Form
    V_l=(A_D⊗W)/(x_l⊗T_{y_l}W),  P=dim V_l=dM−τ,
    D_l=image(A_D⊗y_l in V_l),  dim D_l=d−1.
Here T_{y_l}W is actual intermediate Segre tangent, not all W; intersection of A_D⊗y_l with x_l⊗T_yW is exactly x_l⊗y_l. P≥d−1 because τ≤M.

For any n distinct projected other true row products, conditional on fixed x_l,y_l, the original pure product variables vary freely across A_D and each B_j. They span all ambient before quotient, hence their images span up to dimension min(n,P) generically in V_l (successive pure-span witness). Likewise further projection to V_l/D_l gives generic rank min(n,P−(d−1)). The two rank-equalities are nonempty rank-opens in the SAME true parameters, so hold simultaneously. Thus EXACT generic intersection dimension between D_l and span of n other projected row products is
    F(n)=min(n,P)−min(n,P−d+1).
D_l is fixed in this conditioning, and no arbitrary-Grassmannian positions or extra pure vector freedom assumed.

Let T_l^ord be span of the other t−1 true ordinary projected rows and T_l^all span of those plus all w Caux projected rows (total m−1 other rows; own ordinary row vanishes modulo x_l⊗T_{y_l}W). Quotient dimensions of their intersections with D_l are the F values for their counts. The reachable target source domain is precisely D_l∩T_l^all, not all of D_l when lower row count. Its quotient by D_l∩T_l^ord has dimension
    s=F(t+w−1)−F(t−1).
This is the exact rank of the Caux coefficient map described next. Thus full ambient row span is no longer required. If s=0 this particular source mechanism gives no rank (no parent defect conclusion).

When s>0 necessarily t−1<P. Choose one FIXED subset J of L0=min(w,P−(t−1)) true Caux labels. Their projected rows are generically independent modulo ordinary T_l^ord and form a basis of T_l^all/T_l^ord: if all w chosen, trivially span with actual projected independence; if fewer chosen, they complete the quotient V_l/T_l^ord. The same pure-span nonempty rank-open supplies this for each l. On D_l∩T_l^all the coordinate linear forms λ_{i,l}, i∈J, in that projected basis, have EXACT combined rank s because kernel is D_l∩T_l^ord. In particular any prescribed j≤s rows among this fixed J are independent on a nonempty open, via existence of some independent rows on a witnessing tuple and permutation symmetry of the actual Caux labels within J. J and its selected mover subsets can be FIXED once for all l; the nonempty chart conditions for each l on the same physical parameters then intersect. No repeated labels equated, no common core changes.

Under previous strict high m−1≥P, t−1<P, formula reduces to s=(d−1)−F(t−1)=min(d−1,P−(t−1)). It also permits positive source rank below high row threshold, as soon as F(t+w−1)>F(t−1); e.g. when t−1≤P−d+1, the condition is m≥P−d+3=dM−L−d+2. This does not supply exact donor local rank below any existing rank evaluator's gate; those ranks still need independent actual proof.

## 2. Actual reachable raw relations and per-label probes

For alpha∈D_l∩T_l^all, expand in the actual projected basis of other ordinary + J Caux rows, lift alpha to a∈A_D (representing a⊗y_l), and lift the relation back to get exactly
    a⊗y_l − Σ_{ordinary i≠l} c_{i,l}(alpha)x_i⊗y_i
             − Σ_{i∈J} λ_{i,l}(alpha)x_i⊗y_i ∈ x_l⊗T_{y_l}W.
Multiply by the SAME actual z_l. Left term is genuine A-direction ordinary radial, right difference belongs to chosen ordinary's true sum of intermediate-axis arms, and other row terms are actual ordinary/Caux Z-direction fibers. After quotient by fixed A_D⊗S the left term disappears. We obtain actual donor kernel relation(s) indexed linearly by the reachable domain D_l∩T_l^all, whose Caux component i∈J is λ_{i,l}(alpha)[y_i⊗z_l]. This follows accepted actual tangent-quotient proof; only reachable domain has changed.

Let Q be genuine receiver cokernel. Choose distinct actual donor ordinary labels l_1,…,l_N. For each define the actual receiving subspace
    Q_i=image(A_R⊗W⊗z_{l_i} → Q).
These are spaces for **measurement only**, not additional fake parent auxiliaries. Define the actual output flag
    F_0=0,  F_i=Σ_{k≤i}Q_k,  Delta_i=dim F_i−dim F_{i−1}.
Use true generic values on common rank-constant chart (see §4 if computing by actual exact evaluators). In particular all donor selected z's occur in S through their own ordinary radials. Crucially the donor Caux y-labels do NOT occur in S or receiver local owner list, even when F_i depends on all selected ordinary labels. Conditional on receiver geometry and all actual designated ordinary core labels, independently variable pure y and a_R produce a⊗y⊗z_{l_i} spanning the full indicated fiber, hence their images span Q_i modulo F_{i−1}. Thus for any j_i≤Delta_i, one can choose j_i independent true probes modulo F_{i−1} using j_i private genuine donor Caux y factors and their actual displacement vectors. This is a nonempty rank-open on the true conditional actual receiver/displacement parameter product. It remains true if the receiver has complicated actual core dependence on the ordinary labels; they are FIXED for this probe selection, and Caux remain free. This is not a claim that S or the fiber quotient is a Segre or a generic subspace.

## 3. Simultaneous transfer into true output flag with common control list

Assume integers 0≤j_i≤min(s,Delta_i), not all zero. Let h0=max_i j_i>0. Fix a single common list I⊂J of h0 distinct Caux mover labels, which exists h0≤s≤L0. Introduce one real freely variable displacement vector a_i∈A_R for EACH of these h0 labels, and physical motion x_i→x_i+ε a_i, the same list and parameters regardless which ordinary relation considered. All other actual markings remain unchanged. Because Caux marks do not supply S, fixed A⊗S remains exactly fixed.

For one chosen l_k with j_k>0, take a prescribed j_k-element subset I_k⊂I. By §1 its λ_{i,l_k} rows are independent at a nonempty source rank-open. By §2, on a nonempty actual probe rank-open its a_i⊗y_i⊗z_{l_k} images modulo F_{k−1} are independent. These two opens intersect with all generic rank charts on the SAME actual product (true x,y,z of every owner and all displacement variables). Set the extra a_i for i∈I\I_k to zero for one witness. This yields genuine rank≥j_k of the full common mover restriction to l_k's actual reachable relation image, mapped to Q/F_{k−1}, because λ rows independent and probe images independent. Setting unused displacement zero here establishes a NONEMPTY rank-open condition for rank≥j_k on the full freely variable common list I; we do NOT keep any such zero restriction in the final common tuple.

More explicitly, on rank-constant charts the spaces D_l∩T_l^all, actual projected basis expansion, actual receiver cokernel and flag are tensor-parameter dependent subspaces with local bases given by minors. The actual relation maps and restricted physical transfer rank are expressed by finite linear maps in these bases, with rational coordinates regular on the charts. Thus the stated lower-rank minor condition is open on the generic rank-constant locus, and nonempty by the preceding real witness. Each l_k has such an open in the SAME irreducible joint physical parameter product, including the SAME chosen displacement list I. Its data need not be the same explicit witness as any other l's, and there is no claim independently specialized displacements themselves simultaneously optimal. Taking the finite intersection of these nonempty opens (and all true local/S/flag rank charts) gives ONE common actual tuple and ONE set I of physical movements satisfying every l_k restriction.

For every l_k relation the actual receiving contribution under this one movement is
    alpha ↦ Σ_{i∈I} λ_{i,l_k}(alpha)[a_i⊗y_i⊗z_{l_k}] ∈ Q_k.
This containment in Q_k is exact: the true relation's moved component lies in the same actual Caux row fiber along z_{l_k}, no other last coordinate, and no ordinary owner or other axis motion. Extra movers not in I have zero displacement. There is no independent source-block hypothesis. Within the same physical kernel image choose j_k vectors from this l_k restriction independent modulo F_{k−1}. They lie in Q_k⊂F_k. Earlier chosen output vectors lie in F_{k−1}, so inductively the union of chosen outputs is independent in Q, totaling Σ j_i. This proves rank of the SAME actual donor kernel transfer ≥Σ j_i even if the underlying source relation subspaces overlap (linear output independence already implies adequate independent preimages). We do not add gains blindly for overlapping receiving probes: quotient by the FULL earlier fiber sum prevents any double count.

The physical reduced matrix is exact block triangular [J_D 0; ε B_move J_R], after quotient by unchanged A⊗S, so rank gain over sum of actual local ranks is exactly rank of restricted transfer into Q. The proved lower is therefore a true physical rank improvement ≥Σ j_i. Evaluate any ε≠0 to obtain actual nonzero parent minor. If mixed gap to genuine ambient/raw upper is at most this amount and true child ranks checked, close it. A number h0 of actual moved owners can thus repair much more than h0 independent relations, because every moved full Caux has genuinely separate last-coordinate fiber directions tested through different ordinary z_l. No free transfer matrix or nonlinear spill substituted.

## 4. Generic actual receiver flag measured by quotienting last axis

Assume selected N≤C ordinary donor actual z's are generic independent; since their original physical last-factor vectors are independent free labels this is a nonempty generic open, no change in shared S. The receiver has u_R≥N genuine A_R-aux marks corresponding EXACTLY to these donor ordinary radials. For each i, augment receiver by the whole A_R⊗W⊗span(z_{l_1},…,z_{l_i}) ONLY for dimension measurement. Quotient by that physical subspace. The quotient tensor format has same A_R and intermediate factors, last dimension C−i. The i corresponding actual pure radial labels disappear; each remaining actual owner projects to a genuine same-direction owner because its remaining z coordinate varies freely in the actual quotient conditional on these fixed z's (nonzero if C−i>0), while all other factors unchanged. Full Z-fiber projects to full new Z-fiber. The projected label product is generically free; no arbitrary auxiliary rematching or pretending a full intermediate fiber originally present. Thus if an exact local marked rank evaluator applies to reduced receiver (C−i,u_R−i) with all other actual counts retained, its corank gamma_i is precisely original receiver corank minus dim F_i. For i=C the quotient zero has corank0 without needing positive-dimension evaluator. All rank-open assertions hold jointly on actual common data. Consequently Delta_i=gamma_{i−1}−gamma_i exactly, and can be computed from these independently proved actual generic ranks.

For example high row actual receiver whose exact Hamming evaluator applies with t_R,w_R,u_R, r_R=(a_R M−t_R−w_R)_+, h_R=min(a_R,r_R), q_R=(C−t_R)_+, gamma=(r_R q_R−h_R u_R)_+ and delta=r_R−h_R, the same placement conditions hold in each reduced C (since t_R,w_R,a_R,b_i unchanged). For N≤min(q_R,C), i≤N≤u_R,
    gamma_i=(r_R(q_R−i)−h_R(u_R−i))_+,
    Delta_i=min(delta,max(0,gamma−(i−1)delta)).
If original receiver full or delta=0 this mechanism contributes zero. If delta=1 and source s≥1, and gamma≥N, one actual Caux mover suffices to give rank N across these N ordinary relations (each Delta_i=1); similarly larger delta and s give more per fiber. This is a true exact output-flag measurement, not row/column dimension surmise.

For width1 no receiving ordinary, only v true Caux and u_R A radial marks, its exact rank in any last dimension is C min(v,M)+min(u_R,C(M−v)_+), by true row span then pure point quotient. If ell=M−v>0, gamma=(ell C−u_R)_+, reduced gamma_i=(ell(C−i)−(u_R−i))_+, and thus Delta_i=min(ell−1,max(0,gamma−(i−1)(ell−1))). If ell≤0 receiver already full. These cases supply actual fixed-profile fiber ranks even when high row gate fails in this width1 receiver. Other exact local evaluators at actual quotient profiles may equally be consumed.

## 5. Explicit perfect multi-source family, including one mover exact loss2

Take d≥2, arbitrary intermediate b_j≥2 with L=Σ(b_j−1)=d², M=∏ b_j, and C≥t≥1 with t≤d. (For arbitrary number of intermediate factors, choose d large enough and split d² into positive b_j−1.) On parent (d+1,b_1,…,b_k,C) choose t actual ordinary, u=d(C−t) Aaux, and w+v true Zaux, no other aux, where
    w=dM−L−t,   v=M−d.
All integers nonnegative: M≥L+1, d≥2,t≤d. Split as donor width d with all t ordinary and w Zaux; receiver width1 with all v Zaux; global u Aaux. Donor actual high row m=t+w=dM−L, residual r=L, q=C−t, h=d. Placement holds t≤d. Since h u=d²(C−t)=rq, actual donor rank full dMC. Raw count donor
    t(d+L+C−1)+du+Cw=dMC+t(d−1),
so κ=t(d−1). Receiver local u_R=u+t, ell=M−v=d. Actual rank by width1 formula is MC−t(d−1), injective in nominal raw (u_R+Cv). Thus gamma=t(d−1), and parent raw is sum of these two raw counts, exactly ambient (d+1)MC. There are t donor ordinary z_l generic independent because t≤C. Source formula has P=dM−L−1, n_all=m−1=P, n_ord=t−1≤P−d+1, hence s=d−1 by §1. Receiver flag §4 yields Delta_i=d−1 for i=1,…,t (original gamma=t(d−1), δ=ell−1=d−1). Choose j_i=d−1 for each i, common mover count h0=d−1, total actual gain t(d−1)=both exact mixed rooms. By §3 obtain perfect ambient full rank on parent. No per-axis lower size beyond b_j≥2, no serial dimension enumeration. The physical mechanism handles arbitrary growing loss t(d−1) with only d−1 moved full auxiliary owners; not a claim about all ordinary ranks of these dimensions.

Small genuine example nonbinary four-factor dimensions (3,3,3,3), d=2, intermediate dims3,3 so M=9,L=4, t=2,C=3. u=2,w=12,v=7, parent ordinary2,Aaux2,Zaux19. Nominal raw 2·9+2·3+19·3=81 perfect. Donor width2 full54 with κ2, receiver width1 rank25 with gap2, individually each donor radial fiber image dim1; two flag steps each1. One actual Caux split-vector movement supplies rank2. This is not an all-ordinary (3,3,3,3) rank theorem; marked state.

## 6. Independent GF1009 physical replay of SAME one mover 79→81

Actual 81×87 matrix includes raw duplicate tangent radials. Before movement marked split rank79. One true donor Zaux owner index 2 moves split vector [1,740,0] to [1,740,1], every other genuine original owner and factor unchanged, moved rank81. This independent exact finite witness confirms the physical simultaneous mechanism, not substitute for the symbolic theorem.

```python
#!/usr/bin/env python3
# Multi-ordinary same one physical mover, exact GF1009 replay.
from itertools import product
from hashlib import sha256
p=1009; dims=(3,3,3,3); seed=20270102
def val():
 global seed
 seed=(1664525*seed+1013904223)%2**32
 return 1+seed%1008
def vec(n):return [1]+[val() for _ in range(n-1)]
def basis(n,i):return [int(j==i) for j in range(n)]
marks=[]
for _ in range(2):marks.append((-1,[vec(2)+[0],vec(3),vec(3),vec(3)]))
for _ in range(12):marks.append((3,[vec(2)+[0],vec(3),vec(3),vec(3)]))
for _ in range(7):marks.append((3,[[0,0,1],vec(3),vec(3),vec(3)]))
for _ in range(2):marks.append((0,[basis(3,0),vec(3),vec(3),vec(3)]))
def matrix(move):
 cols=[]
 for owner,(kind,base) in enumerate(marks):
  mark=[v[:] for v in base]
  if owner==move:
   assert 2<=owner<14
   mark[0][2]=1
  for i in (range(4) if kind<0 else [kind]):
   for k in range(3):
    v=mark[:];v[i]=basis(3,k)
    col=[]
    for idx in product(range(3),repeat=4):
     a=1
     for j,s in enumerate(idx):a=a*v[j][s]%p
     col.append(a)
    cols.append(col)
 return [list(row) for row in zip(*cols)]
def rank(M):
 A=[r[:] for r in M];r=0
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
def digest(M):return sha256(('\n'.join(' '.join(map(str,row)) for row in M)+'\n').encode()).hexdigest()
M=matrix(-1)
print('initial shape',len(M),len(M[0]),'rank',rank(M),'sha256',digest(M))
assert rank(M)==79
for owner in range(2,14):
 N=matrix(owner)
 if rank(N)==81:
  print('one actual Zaux moving owner',owner,'split',marks[owner][1][0],'→',marks[owner][1][0][:2]+[1])
  print('moved rank',rank(N),'sha256',digest(N))
  break
else:raise AssertionError('no single rank2 move')
print('actual factors and owner kinds:')
for i,m in enumerate(marks):print(i,m)
print('PASS')
```

Actual Python stdin replay rc=0:
```text
initial shape 81 87 rank 79 sha256 1fa40a5be6353edd56c657fb9878fed902889ddb033c2bcad7868dd58cbeb4c4
one actual Zaux moving owner 2 split [1, 740, 0] → [1, 740, 1]
moved rank 81 sha256 1dd22e54aab219d6625403e42255933d693677c84c7b8990e106d576faf205f9
actual factors and owner kinds:
0 (-1, [[1, 782, 0], [1, 665, 840], [1, 491, 514], [1, 621, 44]])
1 (-1, [[1, 911, 0], [1, 598, 865], [1, 208, 179], [1, 298, 69]])
2 (3, [[1, 740, 0], [1, 119, 366], [1, 697, 264], [1, 907, 258]])
3 (3, [[1, 205, 0], [1, 444, 895], [1, 438, 513], [1, 720, 227]])
4 (3, [[1, 170, 0], [1, 213, 52], [1, 439, 910], [1, 761, 120]])
5 (3, [[1, 171, 0], [1, 402, 381], [1, 620, 911], [1, 902, 481]])
6 (3, [[1, 256, 0], [1, 931, 922], [1, 437, 548], [1, 487, 718]])
7 (3, [[1, 921, 0], [1, 264, 555], [1, 738, 765], [1, 828, 31]])
8 (3, [[1, 902, 0], [1, 673, 336], [1, 867, 202], [1, 133, 244]])
9 (3, [[1, 359, 0], [1, 398, 441], [1, 120, 763], [1, 722, 349]])
10 (3, [[1, 172, 0], [1, 751, 438], [1, 113, 688], [1, 291, 810]])
11 (3, [[1, 373, 0], [1, 548, 407], [1, 718, 649], [1, 472, 139]])
12 (3, [[1, 354, 0], [1, 861, 924], [1, 639, 774], [1, 801, 768]])
13 (3, [[1, 83, 0], [1, 234, 725], [1, 500, 695], [1, 238, 201]])
14 (3, [[0, 0, 1], [1, 456, 395], [1, 578, 45], [1, 716, 95]])
15 (3, [[0, 0, 1], [1, 6, 481], [1, 528, 451], [1, 138, 581]])
16 (3, [[0, 0, 1], [1, 548, 679], [1, 238, 729], [1, 344, 283]])
17 (3, [[0, 0, 1], [1, 898, 29], [1, 876, 527], [1, 550, 785]])
18 (3, [[0, 0, 1], [1, 944, 371], [1, 682, 245], [1, 564, 695]])
19 (3, [[0, 0, 1], [1, 830, 361], [1, 56, 571], [1, 290, 893]])
20 (3, [[0, 0, 1], [1, 636, 47], [1, 438, 1], [1, 752, 67]])
21 (0, [[1, 0, 0], [1, 186, 773], [1, 356, 887], [1, 78, 841]])
22 (0, [[1, 0, 0], [1, 424, 987], [1, 354, 205], [1, 188, 191]])
PASS
```

Scope: exact source coefficient formula for reachable domain, actual measured receiver flag and true local ranks essential. If any gate fails no generic defect inferred; multi-label repair only where true output flag increments suffice. Existing single-label arbitrary-order transfer unchanged; this amendment broadens it with fully actual joint control list and relaxed count, no extra assumptions of independent source relation subspaces.
