# True private C-aux pole transfer with actual receiving-fiber Hall selection; perfect marked rectangles with overlapping receiver fibers

Paper theorem, uses literal physical shared radials and private donor C-axis auxiliary moves, not generic arbitrary transfer coefficients. New method for overlapping receiver fiber images, strengthening the flag-only sufficient condition. In particular supplies a broad marked perfect family, with ordinary count t variable up to roughly half of B. It does NOT close arbitrary ordinary ranks or the C-first alternate lower arithmetic yet. Dependency CP0886 actual binary high-row exact rank, source SHA256 12cbd4bf3f3389eb0f208bc113b4029f0ea3a9243334bbbcd5661f1c7ea5fd8c, and genuine ordinary/frame pole relation principle as in source 33019885e3b05289ea96df7b383db0d0e7a0bc002a3245ec3495e64fcf8f852a. Proof below makes private C-aux and receiver Hall conditions explicit.

## 1. Actual private pole mechanism

Split physical (4,B,C) first factor into A_D⊕A_R, each dim2. Donor has t≥1 actual ordinary and w genuine C-direction auxiliary owners, with t+w=B+1. Other aux A-direction fibers include opposite ordinary radials and any globally given Aaux. Recipient remains genuine actual marked side. Let S⊂B⊗C be span of all ordinary pure cores and A-aux pure cores, so common A⊗S fixed. Non-A auxiliaries, in particular the chosen donor Caux, do NOT put any additional labels in S. Distinct actual donor row owners (ordinary & Caux) have split x_i=(1,ξ_i), genuine physical B vector y_i; generically the B+1 y_i form a frame (every B independent, unique dependence Σ_i c_i y_i=0 with all c_i nonzero). Split chart ξ_i distinct, each actual freely variable.

For each chosen ordinary source l, its true C vector z_l is fixed. Derive actual row identity from frame:
    e⊗y_l = x_l⊗β_l + Σ_{i≠l} λ_il x_i⊗y_i,
    e=(0,1), λ_il=−c_i/[c_l(ξ_i−ξ_l)], β_l=−Σλ_il y_i.
By direct first/second coordinate calculation. Tensor same z_l: left genuine full A radial at ordinary l; first right true B tangent of l; every other row term genuine C-direction whole fiber of its own ordinary or Caux owner. Thus actual raw relation gives kernel after quotient by genuinely fixed A_D⊗S. In particular at a Caux owner i its component is λ_il[y_i⊗z_l]. No A radial added for a Caux owner.

Select j distinct ordinary sources l_1,…,l_j, and j distinct private donor Caux partners i_1,…,i_j; requires j≤min(t,w). Move ONLY these actual Caux split factors x_i→x_i+a_i with a_i∈A_R. All ordinary x/y/z fixed during this physical motion, all other core labels unchanged; S unchanged because Caux no radials and no ordinary moved. For each source l, receiver output of actual kernel relation is exactly
    Σ_{i chosen Caux} λ_il [ a_i⊗y_i⊗z_l ] in true Q=receiver cokernel.
This is a sum of its actual source coefficients and true receiving probes; no arbitrary matrix coefficients inserted.

Suppose the j specified partner probe vectors [a_{i_l}⊗y_{i_l}⊗z_l] are independent in actual Q on a nonempty open of common core/receiver/control data. Then actual transfer rank≥j. Indeed for each paired (ordinary l, its private Caux i_l) choose donor x slopes ξ_l,ξ_i near a common separate center θ_l, with their difference tending ε and all other centers, unmatched labels distinct. For allowed ε≠0 all ξ labels distinct. Scale actual source relation output by ξ_{i_l}−ξ_l; as ε→0, its partner term survives as nonzero scalar −c_{i_l}/c_l times chosen actual probe; all other moved terms vanish because other denominators finite. These scaled outputs regular at limit. Thus nonzero receiving j-minor at limit gives nonzero rational minor for allowed finite ε. Receiver and shared S depend on donor ordinary core labels but not these donor split slopes, so Q fixed during path. This is only leading minor of actual valid raw relations at distinct slopes; no donor rank asserted at coincident labels. Intersect resulting nonempty output rank-open with actual generic donor rank/receiver rank/core frame/S conditions on SAME physical parameter product. With unchanged receiver and fixed A⊗S, reduced map triangular [J_D 0; B_move J_R], so actual rank gain ≥j relative true local ranks. This is physical Caux motion only. No source kernel independence assumed beyond independent actual outputs.

## 2. Hall/Rado criterion with genuine private probe families

For j chosen actual ordinary sources, set Q_l=image(A_R⊗Bspace⊗z_l → Q), with SAME actual z_l as donor ordinary. This fiber only used to measure possible receiving images, not extra parent owner. Assume for every subset J of chosen sources, true
    dim Σ_{l∈J}Q_l ≥ |J|.
Then there exist independent vectors q_l one per Q_l. Elementary proof by induction (linear-space Hall). Necessity immediate. For sufficiency, if some nonempty proper subset I is tight (sum dimension exactly |I|), choose independent representatives for I inductively (span whole its sum), quotient by that sum, and every remaining subset J still satisfies dim≥|J| by condition on I∪J. Choose independent reps there inductively and lift. If no proper nonempty subset tight, choose any nonzero vector in one last space, quotient its line, remaining sums lose at most1 while each had dim≥|J|+1 (integer strict), so again induct. Base single space trivial. This proof gives actual vector existence, not generic independent subspaces assumption.

For each fixed ordinary l, its assigned distinct donor Caux partner i_l has genuine y_i_l free with respect to receiver and S: donor Caux label does not contribute receiver owner/radial, and ordinary l's actual z_l,y_l ARE held fixed. As y_i and prospective physical receiver a_i vary, a_i⊗y_i⊗z_l span the whole fiber A_R⊗B⊗z_l, hence the actual probe image family spans Q_l. We need actual pure probes rather than arbitrary selected q_l: the Hall independent vector tuple gives a nonzero multilinear determinant in some j coefficient coordinates. Express each q_l as finite linear combination of actual possible probes from its own spanning family, expand determinant multilinearly; some choice one actual probe per l has same minor nonzero. Therefore the specified j private Caux y_i_l and a_i_l can give independent receiving probes on a nonempty rank-open conditioned on the true common receiver/ordinary core labels satisfying Hall. Distinct partner labels independent variable supply. Other donor and receiver rank conditions including frame also nonempty opens on same common actual parameter product, intersect. Probe open does not assume receiver independent of donor ordinary z_l or y_l; those are conditioned on as actual shared radials. Thus §1 yields rank gain j even when all Q_l are the SAME subspace (unlike flag increment method that counts only full new fiber quotient). If Hall fails, this gate rejects, no defect inferred. This is a sufficient actual control-rank condition, not arbitrary abstract image selection.

## 3. Exact Hall rank measurement by physical receiver C quotient

Receiver profile t_R=s ordinary, w_R=B−s actual Caux (0≤s≤B), u_R Aaux, no Baux. Thus its high row owner count m_R=B equality. Local CP0886 exact actual receiver corank
    gamma=(B(C−s)_+−2u_R)_+
for B≥3; h=2,r=B. Each chosen donor ordinary l contributes one actual A_R-radial at y_l⊗z_l in this receiver (one of u_R). For any selected subset J of size n≤C independent true z_l (holds generically since all ordinary free factor labels and we choose at most C), add whole A_R⊗B⊗span{z_l:l∈J} ONLY for dimension measurement. Quotienting by it gives actual reduced last factor dimension C−n and removes exactly those n opposite ordinary pure A radials; remaining genuine physical labels project generically freely to quotient conditional on the chosen actual z's, including each Caux's full quotient-C fiber. Therefore CP0886 equality high applies with same m_R=B, ordinary s, u_R−n, C−n; C−n=0 gives actual zero tensor quotient. Its true reduced corank
    gamma_n=(B(C−n−s)_+−2(u_R−n))_+.
The exact true dim Σ_{l∈J}Q_l=gamma−gamma_n, since full receiver augmented cokernel equals this actual quotient cokernel. This is actual same-label radial removal, not counting independent extra arbitrary fibers. Rank-opens original and quotient data nonempty simultaneously. For gamma>0, q_R=C−s>0. For n≤q_R, dim sum=min(gamma,n(B−2)). For n>q_R, dim sum=gamma. Since B≥3, the Hall condition holds for every subset of any j≤min(gamma,t,w,C) chosen donor ordinary labels (B−2≥1). For n=C quotient zero formula trivial; chosen size≤u_R because each donor ordinary counted there.

Thus in this binary recipient equality high profile the actual private pole mechanism repairs
    j=min(t,w,C,gamma)
genuine dimensions relative to both local rank charts, regardless overlap of receiving fiber images. The donor source frame requires m_D=t+w=B+1. If B+1 row labels, donor t ordinary and u_D Aaux, CP0886 strict high rank has residual B−1, b_D=(C−t)_+. For t≤C and 2u_D≤(B−1)(C−t), raw deficiency is exactly t (compute raw=t(B+C)+2u_D+w C, ambient-minus-conormal etc.). If needed gap t and t≤w,gamma, then gain t yields exact parent raw independence when nominal raw total≤ambient. If donor saturated full and gamma≤t,w,C, receiver full is achieved. Do not count perfect/raw closure if actual donor corank remains and movement only fills receiver: local true ranks and nominal upper must be compared explicitly. 

## 4. Explicit arbitrary t perfect family

Integers B≥3, t≥1, 2t≤B+1, d0≥0, s=t+d0≤B. Define C=2t+(B−2)d0, so C≥s (difference t+(B−3)d0>0), C≥t. Assume
    u0=(B−1)(C−t)/2−s
is nonnegative integer. Parent vector format (4,B,C) actual marked counts:
- ordinary t+s;
- A-direction aux u0;
- C-direction aux (B+1−t)+(B−s);
- B aux zero.
Then true generic rank FULL ambient, and raw expected count equals ambient (perfect marked profile). Split donor t ordinary, w_D=B+1−t≥t Caux, receiver s ordinary, w_R=B−s Caux, u0 global Aaux across. Donor local u_D=u0+s actual A radials (global plus receiving ordinary), receiver u_R=u0+t. Exact donor strict high m=B+1:
    residual r=B−1, q_D=C−t, h=2,
    2u_D=(B−1)(C−t).
Hence actual donor full rank 2BC. Nominal donor raw − ambient exactly t by formula (or algebra m=B+1). Exact receiver m=B equality:
    gamma=B(C−s)−2u_R=t
by C=2t+(B−2)d0. True receiver rank raw (ambient−t). Both true local rank statements are nonempty actual opens with original owner core labels, opposite radials literal. Thus parent raw sum = 2BC+t + 2BC−t =4BC ambient. Apply §§1–3 j=t (t≤w_D,C,gamma); for each source pair one distinct actual PRIVATE donor Caux. Receiving Hall holds even if all individual fibers span same gamma-dimensional Q. True physical rank gain t onto whole receiver, donor remains full (actual generic rank and nonzero transfer opens intersect). Therefore full perfect marked rank. No whole ordinary parent claim; all stated dimensions/counts exact. For d0=0 this specializes to C=2t, s=t, u0=(B−3)t/2 (integer); t variable up to half B. This is an explicit family where many ordinary-source private-probe gains simultaneously needed, not merely separate single-l actual ranks.

## 5. Arithmetic and independent physical GF1009 replay

Exact small marked example (4,7,6), t=s=3,d0=0,u0=6,w_D=5,w_R=4. Parent t_total=6 ordinary, Aaux6, Caux9, raw=168 ambient. Donor actual full84, raw excess3; receiver true rank81 gap3. Each single Q_l already spans all Q (B−2=5>gamma=3), so simple full-fiber flag would count at most one source separately, while Hall actual private partner controls allow all3. The script constructs entire literal raw tangent/aux matrix on a new true physical tuple and moves exactly 3 private donor Caux (no ordinary movement). Every other physical factor unchanged.

```python
#!/usr/bin/env python3
# Actual physical perfect marked case with overlapping receiver fibers.
from itertools import product
from hashlib import sha256
p=1009;dims=(4,7,6);seed=20270103
def val():
 global seed
 seed=(1664525*seed+1013904223)%2**32
 return 1+seed%1008
def vec(d):return [1]+[val() for _ in range(d-1)]
def basis(d,i):return [int(j==i) for j in range(d)]
# 3 donor ordinary, 5 donor Caux, 3 receiver ordinary, 4 receiver Caux, 6 global Aaux.
marks=[]
for i in range(3): marks.append((-1,[[1,7*i+1,0,0],vec(7),vec(6)]))
for i in range(5):
 xi=7*i+2 if i<3 else 40+7*i
 marks.append((2,[[1,xi,0,0],vec(7),vec(6)]))
for _ in range(3):marks.append((-1,[[0,0]+vec(2),vec(7),vec(6)]))
for _ in range(4):marks.append((2,[[0,0]+vec(2),vec(7),vec(6)]))
for _ in range(6):marks.append((0,[basis(4,0),vec(7),vec(6)]))
moves={i:vec(2) for i in (3,4,5)}
def matrix(move):
 cols=[]
 for owner,(kind,base) in enumerate(marks):
  mark=[v[:] for v in base]
  if move and owner in moves:mark[0][2:]=moves[owner]
  for i in (range(3) if kind<0 else [kind]):
   for k in range(dims[i]):
    v=mark[:];v[i]=basis(dims[i],k)
    cols.append([(v[0][a]*v[1][b]*v[2][c])%p for a,b,c in product(*[range(d) for d in dims])])
 return [list(row) for row in zip(*cols)]
def rank(A):
 A=[r[:] for r in A];r=0
 for j in range(len(A[0])):
  i=next((i for i in range(r,len(A)) if A[i][j]%p),None)
  if i is None:continue
  A[r],A[i]=A[i],A[r]
  c=pow(A[r][j],-1,p)
  A[r]=[x*c%p for x in A[r]]
  for i in range(r+1,len(A)):
   c=A[i][j]
   if c:A[i][j:]=[(x-c*y)%p for x,y in zip(A[i][j:],A[r][j:])]
  r+=1
  if r==len(A):break
 return r
def digest(M):return sha256(('\n'.join(' '.join(map(str,row)) for row in M)+'\n').encode()).hexdigest()
M=matrix(False);N=matrix(True)
assert rank(M)==165 and rank(N)==168
print('format',dims,'initial shape',len(M),len(M[0]),'rank',rank(M),'sha256',digest(M))
print('moves',moves,'moved rank',rank(N),'sha256',digest(N))
print('PASS')
```

Actual Python stdin rc=0:
```text
format (4, 7, 6) initial shape 168 180 rank 165 sha256 f67eafeefc07bf96eb4989d6bd3f35115087224c5614cd219e3aaab4644dc5e1
moves {3: [1, 217], 4: [1, 264], 5: [1, 987]} moved rank 168 sha256 1ee0eceedbe617661e85621cddb95590b512fd806e6b343e8a8a65ee067aafac
PASS
```

The symbolic theorem uses nonempty actual rank opens and true radial relations; the finite modular witness merely confirms physical setup. No extrapolation from sample. The C-first alternate route for original ordinary lower still needs arithmetic child roster with exact target rank conditions; this perfect marked family not claimed to close that parent. No H3/Lean.
