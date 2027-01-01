# All ordinary ranks in (4,B,B+3), B≥4, via actual paired-radial degeneration and genuine three-column receiver probes

Paper-level new direct proof mechanism for an infinite ordinary Segre family, with no auxiliary owners in the ORIGINAL problem. The family may already be covered by existing min4 AOP/Friedland results; no literature novelty or entire AOP claim. Here both adjacent ordinary critical ranks are closed using actual 2+2 marked split ranks and explicit full receiver probe construction. Dependencies: accepted exact high-row CP0886 (PROOF SHA256 12cbd4bf3f3389eb0f208bc113b4029f0ea3a9243334bbbcd5661f1c7ea5fd8c), actual paired/radial transfer principles in CP0917/CP0923, but present actual ordinary rational relation and probe construction proved below. No Lean/H3 change.

## 1. Exact statement and both critical arithmetic

Let B≥4 integer, C=B+3, vector format (4,B,C) over characteristic zero. For every integer r≥0 the generic affine span of r true ordinary Segre full tangents has dimension
    min(4BC, r(4+B+C−2)) = min(4B(B+3),r(2B+5)).
Thus all ordinary secant ranks have expected dimension for this family. By standard ordinary critical monotonicity it suffices to prove lower critical r_-=2B full raw independence and upper critical r_+=2B+1 ambient full; exact ratio
    (4BC)/(2B+5)=2B+2B/(2B+5)
has strictly fractional last term between0 and1.

Split first vector factor A=A_D⊕A_R of dimensions 2+2. For any split of ordinary owners (and no external aux), each donor ordinary core p_i=y_i⊗z_i contributes its genuine full A radial, so a shared A_R-direction pure auxiliary on receiver; each receiver ordinary similarly contributes shared A_D-direction radial on donor. This is the literal local marked problem, not newly added owners. Both local full outputs share the SAME ordinary core label tuple, and at split positions arise from distinct actual slabs of the original tensor space.

For r_-=2B put B ordinary owners in each slab. Each actual local marked problem (2,B,C;t=B,u=B,v=w=0) lies in CP0886 equality high row m=t=B≥(2−1)B. Its row residual rcell=2B−B=B, column q=C−B=3, h=min(2,B)=2. True exact local rank
    2BC−3B+min(2B,3B)=2BC−B.
Nominal local raw count t(B+C)+2u=B(2B+3)+2B=2B²+5B=2BC−B. The two nonempty local true-rank minor opens intersect in the SAME physical split mark product (each local ordinary variables and opposite pure radial marks are free actual labels for that local problem). Their direct-slab rank sum is 4BC−2B=r_-(2B+5), attaining global raw upper exactly. This proves lower critical, no movement required.

For r_+=2B+1 put B+1 ordinary in donor, B in receiver. Actual CP0886 donor profile (2,B,C;t=B+1,u=B,v=w=0) has rcell=B−1,q=2,h=2, hu=2B≥2(B−1), true full donor 2BC. Receiver (2,B,C;t=B,u=B+1,v=w=0) has row residual B,q=3,h=2, true corank 3B−2(B+1)=B−2>0, rank 2BC−(B−2), equal receiver raw. Both actual local generic rank statements are nonempty open on true common split parameters. Need precisely B−2 rank gain into receiver true cokernel. Next construct actual paired relation outputs spanning it generically.

## 2. True ordinary radial relation formula; paired degeneration without singular rank claim

Label the B+1 donor ordinary owners i=0,…,B, actual y_i∈Bspace, z_i∈Cspace independent physical vectors. On a nonempty generic core open, the B+1 actual B-factor y_i form a projective frame: every B vectors independent, hence unique linear relation up to overall scalar
    Σ_i c_i y_i=0, every c_i≠0.
Use actual generic donor A_D split vectors x_i=(1,ξ_i) with all ξ_i distinct; this is a legitimate affine chart (rescaling actual x_i does not change tangent span). Write e=(0,1)∈A_D. For each donor ordinary source l, projection of others x_i modulo <x_l> is (ξ_i−ξ_l)[e]. The frame relation gives exact coefficient identity
    λ_il=−c_i/[c_l(ξ_i−ξ_l)]  (i≠l),
and in A_D⊗B the equation
    e⊗y_l = x_l⊗β_l + Σ_{i≠l} λ_il x_i⊗y_i,
    β_l=−Σ_{i≠l} λ_il y_i.
Indeed first coordinate equals0 by β definition, and second equals y_l because Σ λ_il(ξ_i−ξ_l)y_i=y_l. Tensoring with actual z_l yields a TRUE raw relation: left is full A_D radial of ordinary l, first right its actual B-direction tangent at z_l, other terms their literal C-direction tangent arms at each true x_i,y_i, variable z_l. No artificial Caux owner.

Let S=span of all actual ordinary core points y_j⊗z_j (both sides). Full A⊗S is fixed by every movement of split vectors, exactly because true full A radial at any ordinary depends only on core, not its split-vector x_j. Modulo A⊗S the left radial vanishes. The right side of above identity therefore indexes a genuine donor kernel relation in actual reduced tangent column map, not arbitrary independent chosen coefficients. Move physical split vectors of ANY selected donor ordinary to x_i+a_i with a_i∈A_R (use a_i=0 for unmoved). All core variables unchanged. The induced image of the source l relation in actual receiver cokernel Q is exactly
    v_l=Σ_{i≠l} λ_il [ (a_i−a_l)⊗ y_i⊗ z_l ].
The subtraction is important when l itself moves: its B-arm contributes a_l⊗β_l⊗z_l, giving the displayed sum. Every output is in a true core fiber with last coordinate z_l; no neglected own-radial movement because the full A radial subspace is fixed.

Suppose a fixed collection of disjoint pairs {i,l} of donor labels is chosen. For each pair move one member by one actual control vector a_pair∈A_R and leave the other unmoved; unmatched labels stay. In receiver Q consider the two genuine crossed probes per pair:
    [a_pair⊗y_i⊗z_l],   [a_pair⊗y_l⊗z_i].
They are actual vectors from the physical relation, not asserted independently freely variable. Assume these probes together span Q on a nonempty generic-open of actual core and motion parameters, to be shown in §3–5.

Prove the actual relation map has generic rank dim Q using a rational degeneration ONLY of donor split ξ variables while all receiver, core, and control data fixed. Assign a distinct scalar center θ per pair and per unmatched label. For pair {i,l}, choose ξ_i=θ and ξ_l=θ+ε (or any distinct nonzero difference for ε≠0); unmatched ξ fixed at their own centers. Take ε avoiding the finitely many unwanted equalities. For each paired source l, scale its actual relation output v_l by ξ_i−ξ_l (its partner difference). Other denominators do not vanish at ε→0 (centers distinct); the scaled output has a finite limit
    −(c_i/c_l)[(a_i−a_l)⊗y_i⊗z_l].
For partner source i analogously limit is nonzero scalar times the reciprocal probe. Coefficients c_i nonzero and differences a_i−a_l=±a_pair. All these scaled outputs are rational in ε with no pole at limit, since only one partner denominator was tending0. Their limiting vectors span Q by the probe condition. Therefore some full receiving minor of the scaled actual outputs is nonzero in the limit, hence a nonzero rational function, and nonzero at permitted ε values. This is an actual physical rank witness for distinct donor split vectors. In particular we do NOT assert donor full rank when two x_i exactly coincide; no singular limit is used as full-rank actual tuple. All λ and scaled relation computations use actual generic frame labels and distinct x at nonzero parameters.

The conclusion gives a nonempty open where these explicit actual kernel relations' receiving image spans Q: use rational coefficients from frame minors and actual receiver rank chart. Intersect with the nonempty donor-full and receiver-rank opens on the SAME joint actual physical parameter product, which is irreducible. Equivalently a generic full donor minor is a nonzero polynomial in actual core/x variables, and the nonzero relation image minors hold on another nonempty open of those variables. There is no requirement a particular degeneration path maintain donor rank at the ε-limit, or that separately specialized witness tuples physically coincide; the joint generic open suffices. Receiver geometry independent of donor split x (but NOT independent of donor core y,z). We leave donor core labels unchanged throughout.

Finally quotient original tensor space by genuine fixed A⊗S. Each ordinary's reduced core tangent subspace is unchanged by split-vector motion. Actual reduced column map has block triangular form [J_D 0; B_move J_R], with receiver original split owners unchanged and donor same first component. Rank equals rank J_D+rank J_R+rank(π_Q B_move|ker J_D) in this quotient. Restoring fixed A⊗S, original rank increases over sum of local ranks by that exact transfer rank. The relation map above spans Q, so true parent full 4BC. It remains to exhibit actual generic full span of crossed probes in Q; the following explicit receiver witnesses do so for every B≥4.

## 3. Receiver coordinate witness and row-pair abstraction

At a valid physical coordinate receiver specialization, take B receiving ordinary labels at true B basis vectors e_r and distinct C basis vectors f_r (r=1,…,B), and distinct receiver A_R split lines x'_r. The remaining last-factor coordinates use three basis vectors g_0,g_1,g_2. Write conormal as row coefficients H_r(z)∈A_R^*. Full C-arm row constraint x'_r kills one A direction, so H_r(z)=ell_r f_r^*(z) for a fixed nonzero annihilator line ell_r of x'_r and a scalar linear form f_r^* on C. These ell_r are pairwise independent (nonproportional). At occupied ordinary column f_j, row r≠j is killed by x'_j column arm (distinct x'_r,x'_j), and row r=j killed by its own full A radial. Thus after RECEIVER OWN ordinary constraints, all conormal entries on the first B C coordinates vanish, leaving exactly 3B scalar variables f_r^*(g_a), a=0,1,2. This is actual CP0886 coordinate model, no generic assertion about specialized row labels. Every donor ordinary p=y⊗z adds shared true receiver A_R radial condition H(y,z)=0 (vector of two scalar equations). A crossed probe a_control⊗y_i⊗z_j is a literal scalar equation H(y_i,z_j)(a_control)=0. To show actual combined receiver+probe span full, we may impose these row constraints in any order.

Group 2m rows into m disjoint pairs G={r,s}. Assign each group a missing color c∈{0,1,2}. For that group put TWO donor actual pure labels, both with y=e_r+e_s, one at z=g_d for each of the two d≠c. (y is one physical vector in single B factor, admissible; no higher-order grouping here.) Their shared A-radial constraints kill both row scalar values at each d≠c, since ell_r,ell_s independent. After these base radial marks the pair's only remaining two scalar variables are f_r^*(g_c), f_s^*(g_c). A mark of group color c with its z=g_d can be paired with mark of group color d with z=g_c. The cross probe at first group's y and partner's z=g_c imposes exactly one scalar evaluation
    ell_r(a_pair) f_r^*(g_c)+ell_s(a_pair) f_s^*(g_c)=0.
Reciprocal probe imposes the analogous one in partner's group. Hence if both base marks of a group receive such pair partners, two independent receiver control directions eliminate its two variables. Choose globally pair directions in A_R pairwise independent and none annihilated by any ell_r; finite conditions possible over infinite field. Then two distinct pair incidences for one group impose independent evaluations (because ell_r,ell_s form dual basis). A group with one paired base mark has one equation with BOTH coefficients nonzero, leaving exactly one scalar degree, which is killed by imposing either row scalar zero. We use these facts repeatedly. Some pairs may connect to extra labels rather than reciprocal groups; we ensure their partner z has coefficient1 on the group's missing g_c, so same effect (other coordinates already zero). 

Let m=⌊B/2⌋, write m=3n+e with e=0,1,2. Give n groups each missing color, and one additional group each of the first e colors 0,…,e−1. For any two colors c,d, reciprocally pair as many c→d marks and d→c marks as possible, with all n common groups used. When counts unequal choose excess group's marks to be unpaired as specified below. These pairings are disjoint at label level because each group has exactly one mark for each other color. Remaining extra donor labels bring total to B+1. All constructions below use original ordinary labels only: in receiver their pure core radials are true opposite-side contributions; the only cross vectors are those from the eventual disjoint-pair actual relation formula.

## 4. Even B=2m: one extra donor label, all three remainder cases

Case e=0 (m=3n): equal color group counts, every base mark paired reciprocally. Thus both variables in every group eliminated by the crossed probes on their two distinct pair incidences. Extra (B+1st) donor label arbitrary genuine pure mark, unpaired; no additional contribution needed. Combined conormal zero.

Case e=1: one excess group of color0; match the n other groups per color reciprocally and leave BOTH base marks of that one excess group unpaired. All other groups have two crossed equations each and are zero. Excess group two remaining scalars at g0 killed by extra shared A radial mark on its own y=e_r+e_s, z=g0, since ell_r,ell_s independent. Unpaired extra. Combined conormal zero.

Case e=2: one excess group G0 color0 and another G1 color1. Match the extra groups' base marks z=g1, z=g0 reciprocally with each other, and leave their z=g2 marks unmatched; all n balanced groups fully paired. Thus each excess group has exactly ONE crossed equation on its two scalars, with both coefficients nonzero. Extra donor pure y=e_r+e_s using ONE row r of G0 and ONE row s of G1, and z=g0+g1. Since these groups' base radials already kill other coordinates, evaluation on this extra mark is exactly ell_r f_r^*(g0)+ell_s f_s^*(g1)=0; distinct lines independent, both row scalars zero. The existing cross equations then kill remaining scalar in each excess group. Extra label unpaired. Combined conormal zero. This works even m=2 (B=4), n=0; no dependence on nonexistent common groups.

All even cases have exactly B base labels +1 extra=B+1 donor labels, disjoint pair assignment explicit, endpoint controls one independent vector per pair.

## 5. Odd B=2m+1: one singleton row, two extras; all three remainder cases

Use m row groups as above and a singleton row r_* with three scalar variables f_*^*(g_0),f_*^*(g_1),f_*^*(g_2). There are 2m=B−1 base donor labels, TWO extra labels, both with y=e_*. Singleton is not touched by base marks. Use directions nonzero on ell_* in addition to all previous finite conditions. B≥5 so m≥2.

Case e=1: one excess group of color0, unmatched base marks at z=g1 and g2. Pair each with one of the two extra singleton labels, both extra z chosen g0. Thus the excess group receives two correctly targeted crossed constraints at g0 and is zero. All other group matchings complete. Singleton extra A radials kill f_*^*(g0); reciprocal cross probes on singleton y use partners' z=g1,g2, and nonzero ell_*(a_pair) kills both remaining singleton scalars. Combined zero. Duplicate singleton core marks here are allowed actual lower witness of augmented span, not claimed generic frame; generic opens handled below.

Case e=2: excess groups G0 color0 and G1 color1 have reciprocal extra pair between them and each unmatched z=g2 base mark, as even case. Pair each unmatched mark with an extra singleton label, extra z=g0 for G0, g1 for G1. Thus both missing group equations supplied, every group zero. Singleton A radial evals kill g0,g1 scalar; reciprocal cross of singleton to either z=g2 partner kills g2, combined zero.

Case e=0: equal counts, m≥3 so there is a reciprocal base pair. Choose one such pair of marks i,j, from group colors c,d respectively; their original z labels are g_d,g_c. Let e' be the third color ≠c,d. Break this one pair. Instead pair i with first extra singleton label at z=g_c+g_{e'}, and j with second extra singleton label at z=g_d. The old group i still receives its required crossed equation at missing c (extra component e' already zero by earlier group base radials). Group j likewise receives missing d. All other base group pairings retained; choose distinct control directions so every group's two equations independent. Singleton A radial marks kill f_*^*(g_c+g_{e'}) and f_*^*(g_d). Reciprocal cross on singleton from the partner j whose base z=g_c gives f_*^*(g_c)=0; combined f_*^*(g_{e'})=0 (and the other reciprocal cross at g_d harmless redundant). Thus singleton zero as well.

All odd cases have exactly 2m+2=B+1 donor pure labels, and disjoint pairs (replacement edges do not share endpoints). Every vector used is actual y in B and z in actual C free subspace; controls true A_R. Extra singleton/group constraints combine only after base radial rows and crossed equations as specified; imposing in any order gives same final zero conormal.

## 6. From these witnesses to the actual ordinary theorem

Sections 3–5 construct genuine receiver ordinary labels, all B+1 actual donor pure core labels y,z (hence their shared receiver radial fibers), and actual control directions per fixed pair, such that receiver span plus both reciprocal crossed probes of all chosen disjoint pairs is full receiver ambient. This is a NONZERO MINOR in the actual joint label+control variables, since all columns are literal physical receiver tangent/radial vectors and the specified crossed pure vectors. Some chosen donor y or z coincide; the coordinate witness need not itself have donor y frame, actual generic receiver corank, or independent S. Only rank of augmented receiver span asserted at this witness. As the parameter product is irreducible, this nonempty augmented-full rank open intersects generic actual receiver-rank open from §1, donor y-frame open from §2, any true shared S rank chart, and all other actual nonzero factor conditions. Thus choose one common core/receiver/control tuple where receiver true Q dimension B−2 and paired probes span Q. Source rational degeneration §2 (specializing only donor split x, not these cores) proves nonempty actual transfer-full open in the full joint product. Intersect with donor full true rank as explained there. Consequently actual motion one ordinary per chosen pair gives rank gain B−2 over 4BC−(B−2), i.e. full ambient. Upper critical closed.

Together lower and upper critical actual ranks from §1 complete all ordinary r: any subset of a tangent tuple independent at r_- stays independent and yields a true rank lower witness at every r<r_-; any ordinary tuple extending a full-span one at r_+ remains full for every r>r_+. The generic rank lower transfers by nonzero minors, standard raw/ambient upper. This proves stated expected affine rank for every B≥4,C=B+3 and every ordinary r. This proof does not extrapolate to other C or to all min4 shapes without the explicit rank/probe argument.

## 7. Independent exact physical replay

The Python 3 GF1009 replay below first tests the receiver coordinate construction for B=4,…,9 (all six parity/remainder combinations). Its reduced matrix is exactly the 3B scalar conormal coordinates just derived from actual receiver own tangents; every row is a literal scalar A radial or actual cross probe evaluation on ell_r and true y,z. Some specialized radial-only ranks are below generic original receiver rank, AS ALLOWED; augmented rank is always3B. Second it builds entirely physical full parent ordinary tangent columns at two new genuine tuples (4,5,8) and (4,6,9) using same pair lists, one actual ordinary split-vector move per pair. Exact ranks before/after are ambient−(B−2)→ambient, as predicted. Finite checks support symbolic all-B proof, do not replace it. No inherited finite witness reexecuted.

```python
#!/usr/bin/env python3
# Physical receiver-coordinate replay for each color/parity case; and full ordinary parent replay.
from itertools import product
from hashlib import sha256
p=1009
def basis(n,i):return [int(j==i) for j in range(n)]
def add(x,y):return [a+b for a,b in zip(x,y)]
def rank(A0):
 A=[r[:] for r in A0];r=0
 if not A:return 0
 for j in range(len(A[0])):
  i=next((i for i in range(r,len(A)) if A[i][j]%p),None)
  if i is None:continue
  A[r],A[i]=A[i],A[r]
  c=pow(A[r][j],-1,p)
  A[r]=[x*c%p for x in A[r]]
  for i in range(r+1,len(A)):
   c=A[i][j]
   if c:
    A[i][j:]=[(x-c*y)%p for x,y in zip(A[i][j:],A[r][j:])]
  r+=1
  if r==len(A):break
 return r
def digest(A):
 return sha256(('\n'.join(' '.join(map(str,row)) for row in A)+'\n').encode()).hexdigest()
def pair_pattern(B):
 m=B//2;n=m//3;extra=m%3
 groups=[];colors=[]
 for c in range(3):
  groups.append(list(range(len(colors),len(colors)+n+int(c<extra))))
  colors += [c]*(n+int(c<extra))
 assert len(colors)==m
 labels=[];lab={}
 for g,c in enumerate(colors):
  y=add(basis(B,2*g),basis(B,2*g+1))
  for d in range(3):
   if d!=c:
    lab[g,d]=len(labels);labels.append((y,basis(3,d)))
 pairs=[]
 for c in range(3):
  for d in range(c+1,3):
   for g,h in zip(groups[c],groups[d]):
    pairs.append((lab[g,d],lab[h,c]))
 def used():
  return {i for pair in pairs for i in pair}
 if B%2==0:
  if extra==0:
   labels.append((basis(B,0),basis(3,0)))
  elif extra==1:
   g=groups[0][-1]
   assert lab[g,1] not in used() and lab[g,2] not in used()
   labels.append((add(basis(B,2*g),basis(B,2*g+1)),basis(3,0)))
  else:
   g,h=groups[0][-1],groups[1][-1]
   assert lab[g,2] not in used() and lab[h,2] not in used()
   assert (lab[g,1],lab[h,0]) in pairs
   labels.append((add(basis(B,2*g),basis(B,2*h)),add(basis(3,0),basis(3,1))))
 else:
  single=basis(B,B-1)
  if extra==0:
   i,j=pairs.pop(0)
   c=next(k for k,x in enumerate(labels[j][1]) if x!=0)
   d=next(k for k,x in enumerate(labels[i][1]) if x!=0)
   e=3-c-d; assert c!=d
   k=len(labels);labels.append((single,add(basis(3,c),basis(3,e))))
   l=len(labels);labels.append((single,basis(3,d)))
   pairs.extend([(i,k),(j,l)])
  elif extra==1:
   g=groups[0][-1]
   for i in (lab[g,1],lab[g,2]):
    assert i not in used()
    k=len(labels);labels.append((single,basis(3,0)));pairs.append((i,k))
  else:
   g,h=groups[0][-1],groups[1][-1]
   for i,c in ((lab[g,2],0),(lab[h,2],1)):
    assert i not in used()
    k=len(labels);labels.append((single,basis(3,c)));pairs.append((i,k))
 assert len(labels)==B+1 and len(used())==2*len(pairs)
 return labels,pairs
def receiver_replay(B):
 labels,pairs=pair_pattern(B)
 # Scalar line ℓ_row = (-(row+1),1), 3 actual free C columns.
 ell=[[-(r+1),1] for r in range(B)]
 def ev(y,z,a):
  return [(y[r]*z[c]*sum(a[k]*ell[r][k] for k in range(2)))%p
          for r in range(B) for c in range(3)]
 A=[ev(y,z,a) for y,z in labels for a in ([1,0],[0,1])]
 radial=rank(A)
 for h,(i,j) in enumerate(pairs):
  a=[1,B+2+h]
  A.append(ev(labels[i][0],labels[j][1],a))
  A.append(ev(labels[j][0],labels[i][1],a))
 assert rank(A)==3*B
 print('receiver B',B,'radial',radial,'augmented',rank(A),'variables',3*B,
       'pairs',pairs,'sha',digest(A))
for B in range(4,10):
 receiver_replay(B)
# Independent actual full parent finite instance, no grouped/abstract row columns.
def parent_replay(B):
 C=B+3;dims=(4,B,C);seed=20270101+B
 def vec(n):
  nonlocal seed
  v=[1]
  for j in range(n-1):
   seed=(1664525*seed+1013904223)%2**32
   v.append(1+seed%1008)
  return v
 _,pairs=pair_pattern(B)
 xi=[None]*(B+1); moves={};center=1
 for i,j in pairs:
  xi[i]=center;xi[j]=center+1;center+=7
  moves[i]=vec(2)
 for i in range(B+1):
  if xi[i] is None:xi[i]=center;center+=7
 marks=[[[1,xi[i],0,0],vec(B),vec(C)] for i in range(B+1)]
 marks += [[[0,0]+vec(2),vec(B),vec(C)] for _ in range(B)]
 def matrix(move):
  cols=[]
  for owner,base in enumerate(marks):
   mark=[v[:] for v in base]
   if move and owner in moves:mark[0][2:]=moves[owner]
   for i,d in enumerate(dims):
    for k in range(d):
     v=mark[:];v[i]=basis(d,k)
     cols.append([(v[0][a]*v[1][b]*v[2][c])%p
                  for a,b,c in product(*[range(z) for z in dims])])
  return [list(row) for row in zip(*cols)]
 M=matrix(False);N=matrix(True)
 assert rank(M)==4*B*C-(B-2)
 assert rank(N)==4*B*C
 print('physical parent',dims,'shape',len(M),len(M[0]),'split rank',rank(M),
       'moved rank',rank(N),'pair controls',moves)
 print('physical split SHA',digest(M),'moved SHA',digest(N))
for B in (5,6):
 parent_replay(B)
print('PASS')
```

Actual Python stdin execution rc=0:
```text
receiver B 4 radial 10 augmented 12 variables 12 pairs [(0, 2)] sha 4ff8d7939068edae0809685594c0acd95e4c0ccde58aec7e6d8e60a50bc9ee0a
receiver B 5 radial 10 augmented 15 variables 15 pairs [(0, 2), (1, 4), (3, 5)] sha 1527412a2587602c0751fa1a38846f8ccbd932958cc5a9b45288c4a52075fabd
receiver B 6 radial 13 augmented 18 variables 18 pairs [(0, 2), (1, 4), (3, 5)] sha 62791612496c6af02321abe654a4bf142146dcc43ee3da944238eb3f4f635d9f
receiver B 7 radial 14 augmented 21 variables 21 pairs [(1, 4), (3, 5), (0, 6), (2, 7)] sha d77c032f7f34ca66e1359d9b1256a13f57de54a78a42788d43ed4089e0e4d924
receiver B 8 radial 18 augmented 24 variables 24 pairs [(0, 4), (1, 6), (5, 7)] sha b8855167acd97a5da0fbfe47c34458a6bb82abe0c64529055a1aa9ff0e6bb8f5
receiver B 9 radial 17 augmented 27 variables 27 pairs [(0, 4), (1, 6), (5, 7), (2, 8), (3, 9)] sha ce2d869184cb6123e292419d581546389dae66b2a01fde703db9b96a01f9cc3b
physical parent (4, 5, 8) shape 160 187 split rank 157 moved rank 160 pair controls {0: [1, 34], 1: [1, 941], 3: [1, 908]}
physical split SHA fb3b8f6c3e1581e3ada4026cf20ba08763b3639b7e2a2b7201454dbec3f6b43e moved SHA e0bb005e401373804b38fafb6e788db275ca2864a72c4d4d36e97f596ad5a80f
physical parent (4, 6, 9) shape 216 247 split rank 212 moved rank 216 pair controls {0: [1, 351], 1: [1, 822], 3: [1, 865]}
physical split SHA a138edcc6c181e6c2c07447262a179942347b08dcc889d3e0961ae8d8194a37f moved SHA aa435a27b274b8867848c0b6cd13018145dd5138e6e214350e216ed06de1f578
PASS
```

Scope and novelty caution: new proof mechanism reaches an actual ordinary global critical family by rational actual paired movement, not just marked profiles. Known min4 classification may already prove same ordinary family, so no literature novelty or complete AOP is claimed. Singular split coincidences used ONLY to evaluate rational leading minor, actual full rank achieved on genuine distinct-label generic tuple. No fabricated independent matrices, no extra parent auxiliary owners, no H3/Lean implementation.
