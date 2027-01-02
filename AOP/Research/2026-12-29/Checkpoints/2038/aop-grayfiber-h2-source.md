# Actual rotating Gray-fiber theorem with weak persistent populations: off-axis excess H as small as 2

Paper-level theorem, no Lean or numerical rank assertion. Consumes the actual original Gray-fiber scalar labels/Schur steps (source ad0fd0465aa1471f4500e21f1d50411f36e78d4c8e7546f810c66276e0792675) and the signed-prefix/four-state palette refinement (source 266e1a7ac3731edf0735a28cff0932e4342b4ff98a1e6fcb93e47a38bb0ea19d). Here the genuinely new piece is a weaker persistent population pattern with exact sign inequalities even at the critical rounding residues; it reduces the off-axis capacity below 2F. Independent audit required. This handles the genuine H=2 regime (e.g. one actual width-3 axis in addition to the designated axis), not just a reduction of large numerical cutoffs.

## 1. Theorem

Let X be an actual Segre core of ambient P and affine tangent width F0=L0+1. Adjoin one actual axis of width d and a nonempty list of further actual widths c_j≥2. Write M=product c_j, H=sum(c_j−1), F=L0+d+H, z=P/F. Suppose actual ordinary core independence at ceil(z+3). Assume

  d≥32, d≤L0/16, H≤L0/200, MH≤F/20,
  z≥100, dz≥16F, Hz≥19F/10.

Then every ordinary rank of the full actual format has expected affine secant dimension min(rF,dMP).

Use exactly the genuine Hamming Hamilton path and centered rounding from the preceding refinement: p=floor(dMP/F) or ceil(dMP/F), Ω=dMP−Fp, |Ω|<F, R(x)=floor(x+1/2),

  s_j=R(jp/M)−R((j−1)p/M), 
  ω_j=R(jΩ/M)−R((j−1)Ω/M), x_j=s_j/d,

  e_j=dP−(L0+d)s_j−sum_{j'~j}s_j'.

We have |e_j|≤2F, |x_j−z|<2/d and more precisely |s_j−dz|<1+1/M. All s_j are floor(p/M) or ceil(p/M), hence differ by at most one throughout the graph. The latter holds since R(x+b)−R(x) is floor b or ceil b, applied with b=p/M. Signed prefix flow −Σ_{j≤k}(e_j−ω_j) has edge magnitude ≤(L0+d)/2+MH+1/2≤0.56F and adjusts each fiber to room ω_j, each with the sign of Ω or zero. Each fiber sends/receives total at most 1.12F, exact integer counts.

Use precisely the rotating four-state variable palette from the preceding theorem with m=ceil(d/2) donors, n=d−m recipients. There are m−2 fixed persistent donors, rotating adjacent variable donor pairs, and n−2 persistent recipients. Adjacent donor sets swap one donor/recipient. At an interior path word the predecessor and successor swapped donors are distinct, and their swapped recipients distinct. As before n−2≥d/4.

## 2. Exact new weak populations

Within each fiber let a=floor x_j, r=s_j−da (integer 0≤r<d), f=r/d. We call variable palette states active, other states persistent. Assign integer populations as follows. All changes are by integral unit steps on distinct indicated persistent states.

* Low fraction f≤1/4. Initially put a+1 in all donors and a−1 in all recipients. The total excess over d a is r0=m−n∈{0,1}. If r≥r0, increase r−r0 persistent recipient populations by one (to a). This is feasible since r−r0≤d/4≤n−2. If r<r0, necessarily d odd, r=0, and decrease one persistent recipient by one (to a−2). No active state is modified. A recipient with population a is called weak.
* High fraction f≥3/4. Initially put a+2 in all donors, a in all recipients. The total excess is 2m∈{d,d+1}. Decrease 2m−r persistent donor populations by one (to a+1), feasible since the count is ≤d/4+1≤m−2 for d≥32. No active state is modified. A donor with population a+1 in this branch is called weak.
* Middle 1/4<f<3/4. Initially put a+1 in donors, a in recipients, but increase the two active donors to a+2 and decrease the two active recipients to a−1. These paired changes cancel, so total excess is m. If r≥m increase r−m persistent donors by one; otherwise decrease m−r persistent recipients by one. The counts fit since r−m≤d/4 and m−r≤d/4+1/2, both bounded by m−2,n−2 respectively.

Thus in every fiber the exact sum of t_ij is s_j. All donor deviations t−x_j are between 0 and 7/4 inclusive, all recipient deviations x_j−t between 0 and 2 inclusive. Every active donor/recipient deviation has the appropriate sign and magnitude at least 3/4 (in the middle the active magnitude is at least 5/4). Every nonweak state has deviation of its appropriate sign with magnitude ≥1/4. We have z−3≤t_ij≤ceil(z+3) since |x_j−z|<2/d≤1/16; all counts positive.

## 3. Actual signs at weak persistent states; no hidden small residue exclusion

The literal coordinate-word raw tangent width is

  R_ij=L0 t_ij+s_j+sum_{j'~j} t_i,j'.

Core independence at ceil(z+3) and the generic pure scalar increment lemma of the original Gray proof give genuine local rank min(P,R_ij), jointly with required named scalar deletion/insertion ranks. Put E_ij=P−R_ij. As before,

  E_ij=e_j/d−L0(t_ij−x_j)−sum_{j'~j}(t_i,j'−x_j').

For nonweak states the intended sign is strict because

  (1/4)L0−2H−2F/d ≥(9/40)F−F/100−F/16 >0,

using L0≥(9/10)F. For active states the stronger margin is

  (3/4)L0−2H−2F/d ≥(27/40)F−F/100−F/16 >0.56F.

Weak states require the actual integer structure, not this estimate. Fix such a fiber, write E0=P−F a with a its floor x_j. Expanding the exact raw formula gives

  E_ij=E0−L0(t_ij−a)−r−sum_{j'~j}(t_i,j'−a).

For a weak recipient we are in the low branch with r≥1 (no increase when r=0). Its state i is a persistent recipient in EVERY fiber. Each neighbor has s'∈[s_j−1,s_j+1]⊂[da,d(a+1)) because r≥1, f≤1/4 and d≥32. Thus its floor is the SAME a, and its recipient population is always ≤a, even if its fraction lies in the middle branch. It follows E_ij≥E0−r. We prove E0≥r. If r=1, s_j>da implies p/M>da since each s_j is a floor or ceil of p/M; then integer p≥daM+1 and both adjacent critical definitions give z>a, hence integer E0=P−Fa≥1. If r≥2, the bound |s_j−dz|<1+1/M≤3/2 gives

  E0=F(z−a)>(F/d)(r−3/2)≥ (F/d)(r/4)>r,

since F/d≥17. Hence weak recipient room is nonnegative (zero allowed), never a kernel donor.

For a weak donor we are in the high branch and r'=d−r≥1. Its state i is a persistent donor in EVERY fiber. Each neighbor has s'≥s_j−1≥da, hence floor at least a, and all donor populations are at least one more than their local floor. Therefore sum_{j'~j}(t_i,j'−a)≥H, whence

  E_ij ≤ E0−L0−r−H =−(F−E0)+r'.

If r'=1, s_j<d(a+1) implies p/M<d(a+1); then p≤dM(a+1)−1, so both adjacent critical definitions give z<a+1, and integer F−E0≥1. If r'≥2, |s_j−dz|<3/2 gives F−E0=F(a+1−z)>(F/d)(r'−3/2)≥(F/d)r'/4>r'. Thus E_ij≤0. Weak donor may have size zero, but never positive room.

Consequently the donor/recipient designation is true for all blocks, with zero-size kernel/coker allowed only in persistent states. Active states still have sufficient strict room for their one path-edge incidence. The size of ANY original donor kernel is bounded above by

  (7/4)L0+2H+2F/d
   ≤ (7/4)F+(1/4)(F/200)+F/16
   = (29/16+1/800)F < (73/40)F.

No residue/weak-state exception and no assumption of common generic Hom.

## 4. Actual scalar maps, capacities and final rank

Apply the literal horizontal scalar single-swap lemma, now with the correct zero-size persistent states harmless: horizontal moving owners are original labels at persistent recipient states (no kernel anywhere in these states), and each useful image from a donor state occurs at the unique swapped active recipient in the adjacent fiber. Every common donor state has zero cokernel by §3, even when its local room is zero. All required outgoing labels can be distinct in a source fiber since the pool has at least (d/4)(z−3)≥(97/400) d z≥3.88F>1.12F owners. Each selected donor coefficient row and target pure radial probe is exact and within its true nonzero active room; each active word has at most one incident path edge. The shared core-label rank-open facts yield the independent horizontal selected rows/columns, residual split kernel/image by words, exactly as in the preceding proof. Net residual room per fiber equals ω_j. Every word's remaining donor surplus or recipient room can only decrease, with no sign reversal.

For the vertical matching within one fixed fiber, each donor's required outgoing residual count is <(73/40)F, and there are at least H(z−3)≥(97/100)H z≥(1843/1000)F>(73/40)F actual incoming owner labels at its same state in other neighboring fibers. Hence the identical genuine vertical scalar construction works: choose those distinct original off-fiber labels, set their actual designated-axis motions toward the matched recipient states, their fixed-fiber donor scalar coefficient moves to a fresh pure label at the recipient (different fiber AND different designated state). These original labels never include horizontal owner labels in persistent recipients; the source deletion union and target insertion union are within true original rooms. The fixed fiber rank-open is a polynomial condition in the same global actual vertical rates; designated-axis motion preserves off-axis word indices for all raw columns, yielding exact fiber block diagonal after horizontal projection. Simultaneous nonempty opens of these real parameter choices give all required matching ranks. States with zero-size original or residual spaces contribute nothing. Since every fiber ω_j has common sign, the vertical induces globally maximal rank after horizontal. Apply the original two Schur steps (first projected horizontal plus ε times vertical, then the full actual tangent matrix of genuine owner motions), obtaining both adjacent generic ranks exactly and hence all ranks by deletion/append.

## 5. Explicit unconditional intervals for arbitrary off-axis list with H≥2

Fix any nonempty actual extra list c_j≥2 with H≥2, M=product c_j. Let integers B≥A≥10^6(MH+H+1) be arbitrary, N=AB, L=A+B−2. Independently choose integer C,d in the full intervals

  N−L≤C≤floor(H N/2),     H L≤d≤(H+1)L.

Then the actual format (A,B,C,d,c1,...,ck) has expected ordinary affine secant dimensions at every rank. This includes H=2 with one width-3 factor (five actual factors total), or two binary factors (six total), and unbounded ratio B/A. No residue guard.

Exact arithmetic as in the preceding refinement, with larger upper C interval: N/L≥A/2≥500000(MH+H+1), C≥999N/1000, F0=C+L≥N, L0≥N−1, H≤L0/200, d≤(H+1)L≤N/500000≤L0/16, d≥32, MH≤F/20. Also F=C+L+d−1+H≤C+N/10000≤(1001/1000)C by the same displayed small ratio. Thus z≥1000N/1001≥100 and, using C≤HN/2,

  Hz/F = HNC/F² ≥ 2·1000²/1001² >19/10,
  dz/F ≥ (2d/H)·1000²/1001² ≥2L·1000²/1001²≥16.

For the core ordinary input,

  N−z=N(L+d+H−1)/F≥N(H+1)L/F
      ≥ (2000(H+1)/(1001H))L >(19/10)L.

Since L≫4, ceil(z+3)≤N−L≤C. The **actual** elementary core (A,B,C) independence at every t≤min(C,N−L), proven by independent last-axis vectors and true generic A×B pure projections in original Gray proof §7, applies. Thus the explicit interval result is unconditional. For fixed extras the cubic ratio Q/F³≤dMN/F²≤(H+1)M L/N→0 as A→∞ uniformly B≥A, so existing high-product all-rank theorem Q≥5F³ cannot supply these intervals in general. H=1 and other regimes remain outside the result.
