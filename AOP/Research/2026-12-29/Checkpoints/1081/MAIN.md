# Actual cyclic Fourier normal-span construction and Gale-rank theorem for a growing near-unbalanced ordinary region

2027-01-01. New mathematical candidate to be independently audited, not Lean and not all AOP. This proof is entirely actual rank-one Segre marks in characteristic zero, including its first-order perturbations. It replaces a possible arbitrary Grassmann assumption about projected core tangent hyperplanes by explicitly exhibiting their true normal span.

## Main theorem

Let A,B be integers with

    A≥4, max(A,6)≤B≤2A−2.

(In particular every A≥6 and A≤B≤2A−2; A5,B6..8 and A4,B6.) Define d=A−1, G=A+B−2=d+B−1, H=G+1=d+B, P=AB, r=(A−1)(B−1)=d(B−1)=P−H. For each third vector-space dimension C satisfying

    floor(rG/H) ≤ C ≤ r

the ordinary affine tangent span at every positive number s of generic actual Segre points in dimensions (A,B,C) has dimension min(s(A+B+C−2), ABC). Thus the complete ordinary all-ranks statement holds on this growing near-unbalanced region. No assertion mixed/marked arbitrary aux profiles, other dimensions, or full AOP.

More generally the same construction proves, at the single actual owner count r and ANY third dimension C≥1,

    rank tangent = min(r(C+G), CP).

We will prove the actual projected core normals at r generic pure marks in A×B span H, with every H-subset generically independent. The Gale-rank consumer and adjacent critical arguments are §§6–7. In particular for every A=2k+1≥7, B=A+1=2k+2, r=2k(2k+1), H=4k+2, r/H=k; C=r−k=k(4k+1) is a true perfect format, all ordinary ranks. This is an unbounded minimum dimension family, not dimensions advanced serially.

## 1. Literal Fourier core marks and exact radial quotient

Work over C. Set a-rows 0,...,d, B-columns j=0,...,B−1. Define positive gaps g_0=1, g_2=d−1, all other g_j=d. Their sum is r=d(B−1). Let b_0=0, b_j=Σ_{q<j}g_q. Thus b_1=1,b_2=d+1, and b_j=(j−1)d for j≥3. Use exponent sets U={0,...,d} and V={b_j}. For ζ a primitive r-th root, actual pure marks indexed t∈Z/r are

    x_t=(ζ^{ta})_{a=0..d}, y_t=(ζ^{tb_j})_{j=0..B−1}, p_t=x_t⊗y_t.

Cell (a,j) has residue L=a+b_j mod r. The circular intervals starting b_j, of length A=d+1, cover every residue, and overlap only consecutive intervals. Proof: g_j≤d gives full cover; any two consecutive gaps sum≥d+1 since g0=1 and g2=d−1 are not adjacent, and B≥6. Thus no triple overlap (using circular endpoints, inclusive integer interval [b_j,b_j+d]). Each overlap after edge j at residues b_{j+1}+a, 0≤a≤d−g_j, has exactly two cells: earlier column j row a+g_j, later column j+1 row a, with cyclic j+1. All other residues single. Total number double residues is AB−r=H. Distinct classes list

    D = {1,2,...,d} ∪ {d+1} ∪ {2d,2d+1}
        ∪ {3d,4d,...,(B−2)d,0}.

All listed classes distinct for d≥3,B≥6. (Last set includes wrap edge B−1 to0.) For every residue L choose its representative cell in the latest starting interval, so a double always uses later column. Equivalently choose unique j with L in cyclic [b_j,b_{j+1}−1]; representative row is L−b_j in [0,g_j−1]. These representative cells exhibit r×r Fourier matrix on p_t, invertible since all r distinct residues. Hence true radial span S0=span p_t dim r, W=(C^A⊗C^B)/S0 dim H. Its dual consists exactly of matrices F with residue sums zero; a coordinate for each double L is coefficient of EARLIER cell (later is opposite); all singleton coefficients zero. 

At a small actual perturbation of pure marks, representative radial evaluation matrix stays invertible. Therefore those same non-representative (earlier double) coefficients give an analytic/rational coordinate chart W(ε)^* of dimension H: all representative coefficients are solved from literal radial vanishings. This chart is used throughout, so no independently chosen normal entries.

## 2. Exact owner core normal at Fourier center

At t=0, x_0 and y_0 all 1. Annihilation of its actual core tangent is precisely all row and column sums of F zero (derivatives in either true factor). For each overlap edge j and 0≤a≤d−g_j let v_{j,a} denote coefficient of earlier cell. Its incidence column contributes row e_{a+g_j}−e_a and column e_j−e_{j+1}. Define totals V_j=Σ_a v_{j,a}. Column equations force all V_j equal c. In row sum express in adjacent difference basis e_i−e_{i−1}, i=1..d. Write x_i=v_{0,i−1} for small gap1, y_0=v_{2,0}, y_1=v_{2,1} for gap d−1, and V_j for all large gaps g=d. Row equations become

    x_i + Σ_{j:g_j=d} V_j
             + y_0·1_{i≤d−1} + y_1·1_{i≥2} = 0.

Summing these equations over i, weighted total Σ_j g_j V_j equals zero. This is r c=0, so c=0 in characteristic zero. Thus every large V_j=0, y_0+y_1=0, and middle x_i=0 for i=2..d−1, x_1=−y_0,x_d=−y_1. Unique line. Fix y_0=1, y_1=−1. The normal coefficient vector at t=0 has support exactly S={1,d,2d,2d+1}; its actual nonzero cell matrix entries F0 are

    (row,col,value):
    (1,0,-1),  (0,1,+1),
    (d,0,+1),  (d-1,1,-1),
    (d-1,2,+1),(0,3,-1),
    (d,2,-1),  (1,3,+1).

So true projected tangent U_t=image(T_{p_t}) in W has dimension H−1=G. At each r mark the actual conormal line is obtained by diagonal factor scaling:

    F_t[a,j] = ζ^{−t(a+b_j)} F0[a,j].

It annihilates all radials and true tangent at t; rank conclusion same. Since these r true local tangent ranks at center maximal, the unique normal line varies analytic in any small actual perturbation (a chosen nonzero pivot). Normalize one nonzero earlier coefficient (e.g. 2d) to its center value; all missing-coordinate first derivatives independent of this normalization.

The center normals span only four dimensions; we will now prove genuine simultaneous perturbations give full span H. Do not use their center span as if it were already full.

## 3. Actual frequency-mode deformations and Fourier derivative identity

Allow finite independent scalar amplitudes for coordinate changes of ONLY the following three kinds in actual pure marks, with any mode k∈Z/r:

    y_t[2] → y_t[2] (1+ε a_k ζ^{tk}),
    y_t[0] → y_t[0] (1+ε b_k ζ^{tk}),
    x_t[1] → x_t[1] (1+ε c_k ζ^{tk}).

When several modes on a coordinate are used, sum their amplitudes in the parenthesis. All other coordinates unchanged. These are literal actual factor vectors at each t, not perturbations of arbitrary tensors or independent normal rows. For small ε, actual pure radials stay independent and owner normals unique as above. 

For one mode k let dF_t be normalized derivative. The calculation for t=0 gives dF_0. At arbitrary t, each coefficient of residue L satisfies

    dF_t[a,j] = ζ^{−t(L−k)} dF_0[a,j].

To verify, differentiate radial equations F_t(p_s)=0 for all s; a shifted coordinate on actual p_s adds product character ζ^{s(L+k)}. The residue L derivative sum must equal minus original F0 coefficients in shifted coordinate from L−k, multiplied by ζ^{−t(L−k)}. The displayed formula solves it. Differentiation of tangent equations (row/column vanishing after literal x_t,y_t) uses same factors, with extra ζ^{tk} on the affected coordinate. Both true tangent derivatives therefore satisfy the identity. The fixed normalizing coefficient derivative zero also satisfies it. Rank-uniqueness of the differential equations modulo scale gives the formula exactly. In the analytic dual chart of §1, the normal coordinate indexed L is just earlier-cell coefficient of that residue. Fourier-transform the owner index t (invertible r×r complex transformation). Then center support rows S occupy their own Fourier frequencies S with nonzero scalar coefficients. For a row L and a Fourier-frequency column f, its derivative from one mode is zero unless k=L−f mod r, in which case its coefficient is exactly dF_0 on earlier cell, given by the actual row/col and radial differentiated equations. We shall construct a full-rank derivative minor in all missing rows with frequency columns outside S. Frequency amplitudes are independent, but each is admitted only via the genuine pure-mark factor mode displayed above.

## 4. Complete differential flow formula at t=0

For any one of the three modes, derivative residue sums R_L are determined by shifted F0 cells with their negative coefficients. Assign R_L initially to the representative of L, then unknown earlier-cell coefficient v_{j,a} and its negative at later cell. Derivative row/column target sums follow from literal tangent differentiation:
* if y_j coordinate moved, row target = −F0[:,j], column target zero;
* if x_a coordinate moved, column target = −F0[a,:], row target zero.
Subtract representative assignments from target sums, giving residual b_row,b_col. Write b_row=Σ_{i=1}^d L_i(e_i−e_{i−1}); L_i is sum of residual rows from i..d, so Σ L_i is row-index weighted sum. Row/column equations for unknown variables now are

    V_j−V_{j−1}=b_col[j]   (cyclic),
    x_i + Σ_large V_j + y_0·1_{i≤d−1}+y_1·1_{i≥2}=L_i,
    Σ_j g_j V_j=Σ_i L_i.

Thus column totals V_j determined uniquely by column boundary differences and last weighted sum because Σg_j=r nonzero. For middle i=2..d−1 the exact earlier coefficient is

    x_i = L_i − Σ_large V_j − V_2.                  (★)

For ordinary large-gap row L=b_{j+1} (including wrap0 or special d+1), its earlier coefficient is precisely V_j. The 4 center support coefficients are unnecessary for the new rank check. 

Write c(p) for representative column of circular residue p, a(p) for its row. For an arc from p to q of positive residue length <r, let I_{p,q} denote indicator of column edges crossed in advancing from p to q, i.e. boundaries b_{j+1}∈(p,q] in the circular forward arc. This definition is valid including p or q boundaries. Its column derivative is e_{c(p)}−e_{c(q)}, and weighted sum Σ g_j I_{p,q}(j) = (forward residue length)−(a(q)−a(p)). For each mode below, p, q given modulo r and forward length known; formulas are literal consequences of two nonzero F0 cells. We detail all:
 
* Mode a_k (move y_2): p=2d+k, q=p+1. Radial RHS R_p=−1,R_q=+1. Initial row target e_d−e_{d−1}, column0. After rep assignment, b_row=e_d−e_{d−1}+e_{a(p)}−e_{a(q)}, b_col=e_{c(p)}−e_{c(q)}. Hence V=I_{p,q}, because its weighted sum 1+a(p)−a(q) equals Σ L_i; uniqueness. On ANY large-gap row with frequency f=L−k, V_j nonzero only if f=2d+1 (boundary at q=L). This is a CENTER-SUPPORT frequency. Therefore no a_k contributes to large-gap rows on any selected unused frequencies.

* Mode b_k (move y_0): p=1+k, q=d+k, forward length d−1. R_p=+1,R_q=−1. Initial row e_1−e_d, column0. Residual b_row=e_1−e_d+e_{a(q)}−e_{a(p)}, b_col=−e_{c(p)}+e_{c(q)}. Hence V=−I_{p,q}, weighted sum 1−d+a(q)−a(p)=Σ L_i. On a large-gap row L with frequency f, V_j=−1 exactly for 2≤f≤d (interpreting f as representative 0..r−1); otherwise zero. 

* Mode c_k (move x_1): p=1+k, q=2d+1+k, forward length 2d. R_p=+1,R_q=−1. Initial row0, column e_0−e_3. Residual b_row=e_{a(q)}−e_{a(p)}, b_col=e_0−e_3−e_{c(p)}+e_{c(q)}. Hence V=I_{0,2d}−I_{p,q}. The original arc contains exactly edges 0,1,2, total weighted length 2d. Weighted sum of this difference a(q)−a(p)=Σ L_i. On ordinary large-gap rows L∈{0,3d,...,(B−2)d}, it is −1 exactly for 2≤f≤2d+1 and zero otherwise. For special large-gap row L=d+1 (edge1), it is 1 minus that same indicator.

These formulas include every circular wrap case, since the forward arcs have prescribed lengths 1,d−1,2d<r, and each V is unique from difference+weighted sum. No generic tensor rank assumed.

## 5. Exact derivative determinant on unused Fourier characters

Missing rows D\S are partitioned into
- M: middle small-gap rows i=2,...,d−1, number d−2;
- N: ordinary large-gap rows L=0,3d,4d,...,(B−2)d, number B−3;
- one special row L_*=d+1.

Choose exactly H−4 frequency columns disjoint S as follows:
- If B≥A+1=d+2, M columns f=n d+1, n=3,...,d (d−2). If B=A=d+1, choose n=3,...,d−1 (d−3) plus f=0. (This case has B≥6,d≥5.)
- N columns chosen from low pool {2,...,d−1} (d−2) and high pool {d+1,...,2d−1} (d−1). Since B≤2A−2=2d, required B−3≤2d−3, select any B−3 distinct from these. If B=A use exclusively high pool (enough: B−3=d−2≤d−1).
- Special column f_*=3d+2.

These are in 0..r−1 and mutually distinct: r≥5d, d≥3, and for M n≤B−2 so n d+1<r. All exclude S. Counts total (d−2)+(B−3)+1=H−4.

### Lower-left zero and special column exact zeros

In N rows every M and special column has zero for **all three kinds** of modes by §4, since f_M is 0 or ≥3d+1, f_*>2d+1, none in [2,2d+1] or equal 2d+1. The c_k coefficient on special row/column f_* is +1; its mode k=L_*−f_* is actual. The other two types there zero.

In M rows, all three mode derivatives at special column f_* are zero. Explicitly for row i∈[2,d−1], k=i−3d−2 mod r. In a mode (y2), p=2d+k=(r−d)+i−2, q=p+1; their representatives are in same regular last interval, rows i−2,i−1. Then V=0, L_i=0 (only row adjacent terms at i−1 and d), so (★) zero. In b mode (y0), p=(r−3d)+i−1, q=(r−2d)+i−2. Since B≥6, r≥5d, both in regular intervals at/after 2d, same row pattern i−1,i−2 in consecutive intervals. Then V=−1 exactly one large edge, L_i=−1, giving (★)0. In c mode (x1), p=(r−3d)+i−1, q=(r−d)+i−1, rows equal i−1 in intervals two apart, both regular. V is original edges0,1,2 minus two regular large edges and L_i=0; hence Σ_large V+V2=2−2=0, (★)0. These statements account for all B≥6 and i endpoints, including representative at row0.

Thus special column has only its one nonzero coefficient c_{L_*−f_*}. N rows vanish in M columns, so the selected determinant factors as special entry times determinants of M-block and N-block. (Other entries on special row and in top M vs N columns do not matter.)

### N-block determinant is nonzero on actual modes

A B−3 square matrix with rows ordinary large-gap L (multiples of d) and chosen low/high f. Low entries have b_{L−f} coefficient −1. High entries contain no b, and have c_{L−f} coefficient −1. No a appears in either. Each variable b_{L−f} at low entries is unique among all low entries: if L−L'=f−f' mod r, left divisible by d, right has absolute value<d ⇒ f=f',L=L'. Similarly c-variable at high entries unique among high entries. Therefore choose distinct rows for low/high columns. The determinant coefficient of product of assigned distinct low b variables forces their exact rows/columns; remaining high determinant has unique entry variables, so contains assigned product of c's with nonzero coefficient. No cancellation (even if a high c variable also appears in some low entries: the b monomial already fixes low assignments). If all high, just unique entries. Thus N determinant nonzero polynomial, with actual amplitude variables used in genuine factor coordinates.

### M-block determinant is nonzero on actual modes

For row i and M column f=n d+1 (3≤n≤B−2), choose a mode k=i−f. Its p=2d+k=(B+1−n)d+i−1 mod r, q=p+1, both same regular interval with representative rows i−1,i. Because 3≤B+1−n≤B−2, no exceptional interval. V=0 and L_i=−1, by a-mode row formula (the other adjacent derivative at d). Thus (★) coefficient of a_{i−n d−1} is −1. These variables unique among all M rows and these nd+1 columns by residues mod d: i differ in [2,d−1], so same shift forces i same and n same. For B>A such columns all M columns, determinant has a unique product along any permutation with nonzero coefficient. These a amplitudes are distinct from b,c and do not affect N/special selected rows.

For B=A one column is f0. At row i choose b mode k=i: p=i+1 in col1 row i, q=d+i in col2 row i−1. V=−1 on large edge1, L_i=−2 (initial e1−ed and rep e_{i−1}−e_i), so (★) coefficient −1 of b_i. Choose that row for f0; choose distinct a variables along a bijection of remaining rows to nd+1 columns. The selected product of these a variables fixes those rows/columns because of uniqueness; b_i remains nonzero. All a coefficients in f0 other positions cannot supply the same (d−3)-fold monomial while also supplying the one b term on a different nd+1 column: check a-variable at f0 mode k=i' (residue shift in [2,d−1]), whereas mode i−nd−1 for n≥3 lies in high residues >=r−(B−2)d+1 = d+1 (indeed n≤d−1, r=d², minimal k=d+i−1), disjoint. Thus assigned a monomial forces exact nd+1 columns, no cancellation. N-block all high by choice; it needs only c variables, so independent of extra b_i. 

Together M, N, and special factor determinants nonzero polynomials on actual mode amplitudes. Their product nonzero in characteristic zero (integral domain), even if shared c variable appears in multiple factors. Therefore choose a common actual amplitude tuple with nonzero derivative minor. This is one simultaneous perturbation, not separate witnesses for each row pretending independence.

### Lift derivative to actual full normal span

In full H×r normal coefficient matrix in dual chart, apply invertible Fourier transform on owner columns. Choose columns S plus selected H−4 frequencies. At ε=0 rows S have nonzero diagonal in columns S and zero elsewhere; missing rows all zero. Divide missing rows by ε and take limit. Top support block invertible, upper right zero, missing-row derivative block as above invertible. Thus actual determinant of normal coefficient matrix has nonzero leading coefficient of order H−4. For small nonzero ε true pure radials independent, true owner projected tangent widths G, and actual normals span H at same labeled tuple. No claim of a generic finite-field rank from only arithmetic incidence; the proof directly constructs actual complex pure trajectories and performs their literal derivative.

## 6. Uniform actual normal bases and Gale-rank consumer (all C at r)

Here r≥H because r−H=(d−1)B−2d≥4d−6>0. On irreducible product of r true pure factor label pairs, generic radial independence, projected widths G, and normal-span H hold by the actual witness. Thus some H-subset normals is independent. Permutation of owner labels is transitive on H-subsets, preserving the true product and radial quotient; each specified H-subset independence is therefore a nonempty open. Finite intersection proves generic common tuple on which every H-subset independent, hence every ≤H subset independent. All normals nonzero. 

Fix such an actual tuple with W dimension H and hyperplanes U_i=ker N_i dimensionG. Take third factor C-dimensional and genuine last labels z_i chosen generically. Quotient all pure radial directions C^C⊗S0, dimension Cr. Remaining actual core tangent map is J:⊕_{i=1}^r U_i→C^C⊗W, (u_i)↦Σ z_i⊗u_i. If C≥r, take r independent actual z_i, rank rG. If 1≤C<r, set K=r−C, choose actual full-row-rank matrix Z with columns z_i and basis of its kernel given by columns of r×K matrix g; write g_i the row for owner i. Then kernel of the same tensor map on direct copies W consists precisely of sequences u_i=Σ_{a=1}^K g_{ia} v_a with unknown v_a∈W; unique since g full column rank. Membership u_i∈U_i imposes r scalar equations

    Σ_a g_{ia} N_i(v_a)=0.

For generic g the rows g_i⊗N_i have rank min(r,KH). Indeed if KH≤r, give H distinct owners g_i=e_a for each a; genuine H normals basis, full column rank, remaining g rows arbitrary. If KH≥r, partition all r owners into K nonempty groups of size≤H (K≤r), give g_i=e_a in its group; every group independent normals gives full row rank. In either witness g is full column rank. Such g is genuinely realized as kernel basis of actual Z: choose any full rank linear quotient C^r/col(g)≅C^C, its images of coordinate vectors are actual last labels. Some z_i might be zero at specialization, but generic g/Z labels nonzero by intersecting nonempty rank-open conditions on full rank kernel basis/genuine Z product. Equivalently fix pivot chart for g, form actual Z there (right-kernel basis), full rank minor persists and all z_i≠0 generic. No arbitrary extra tangent space. Thus dim ker J=max(0,KH−r). Rank J=rG−max(0,KH−r)=min(rG, C H). Adding Cr radial gives min(r(C+G),CP). By actual nonzero minors this is generic ordinary rank.

## 7. Full ordinary all ranks in [floor(rG/H),r], including nonperfect

Let C_0=floor(rG/H), C_1=ceil(rG/H). Set α=CP/(C+G), the ordinary expected critical point count. 

If rG/H integer and C=C0=C1, then at s=r theorem §6 gives rank full and raw equals ambient. At smaller s use any subset of same independent actual tangent spaces (raw rank); larger s append arbitrary actual points to full span. All s expected.

If rG/H noninteger and C=C0, write K=r−C=ceil(r/H), so 0<KH−r<H. At s=r theorem §6 gives full upper. At s=r−1 prove actual raw independence by removing one owner i. On the Gale model additionally enforce u_i=Σ_a g_{ia}v_a=0. For generic g the resulting kernel is zero: witness g_i=e_K, choose H distinct other labels for each of K−1 remaining coordinate groups, possible r−1≥(K−1)H (since K−1<r/H). Then v_K=0 and each remaining block of H independent normals forces v_a=0. For K=1 vacuous groups and v1=0. Complete g full rank, hence true generic rank-open realized by last labels as §6. Thus no kernel relation among projected core columns of owners other than i after quotient even by entire S0. Upon actual deletion of owner i the pure radial shrinks to S0' rank r−1; projected true core columns still width G and independent, since projection to W already independent. Add radial C(r−1). Actual raw independence. Arithmetic: r is exactly ceil(α), r−1 floor because raw excess r(C+G)−CP=KH−r is strictly between0 and H, and C+G≥H. Hence both neighboring ordinary critical ranks true; all others by monotonicity.

For any integer C_1≤C≤r, §6 gives independence at s=r (raw≤ambient). If C=C0 perfect already done. Otherwise 0<CP−r(C+G)=C H−rG < C+G: first positive for C>rG/H, second follows equivalently (C−r)G<G, satisfied C≤r. Thus floor α=r, ceil α=r+1. To attain full at r+1, choose actual pure q in core whose projection into W avoids every old hyperplane U_i. Each N_i nonzero on W hence some actual pure product has nonzero evaluation (pure products span full core, images span W). Finite intersection of these nonempty opens on actual Segre pure label product, so choose one simultaneous actual q. It also outside S0. After adding its genuine radial, quotient W/<q> has dimension G; each old U_i maps onto (isomorphism since q∉U_i). Old actual z_i span C^C (C≤r); hence old core tangent images alone already span C^C⊗W/<q>. Add actual r+1 pure radials; full ambient, regardless last label of new point chosen nonzero. This proves upper at r+1 with no new nonradial conjecture. All s expected by monotonicity as above. 

The region C0≤C≤r with A,B as stated is therefore fully closed at ordinary rank level by this new explicit geometric route. It intersects the usual near-unbalanced boundary, but stays strictly below unbalanced threshold C≥(A−1)(B−1)+1 = r+1. No blanket claim for further C, mixed aux, or all AOP. In particular all normal-span results here are at the actual fixed count r; the all-ranks region is exactly what the adjacent-critical consumer proves. Whether past literature already classified parts is separate from this actual proof. All arithmetic and actual ranks stated for vector-space dimensions, not projective dimensions.

## 8. New proof scope, replay purpose

The proof used all genuine factor labels, analytical complex Fourier characters, exact integer derivative system, and actual last kernel basis. No external computational rank result is needed. The replay below is an optional independent check of the symbolic formulas in a small parameter grid, using only integer modular row/column systems, not proof extrapolation. Parent should archive this source unchanged after separate mathematical audit; no Lean representation yet. The main remaining generalization is other A/B ratios (and dimensions far below C0), arbitrary higher order and mixed signs.

```python
import random

P=1009
def rr(M):
    A=[[x%P for x in row] for row in M]
    n=len(A); m=len(A[0]); piv=[]; j=0
    for k in range(m):
        l=next((i for i in range(j,n) if A[i][k]),None)
        if l is None: continue
        A[j],A[l]=A[l],A[j]
        u=pow(A[j][k],-1,P)
        A[j]=[u*x%P for x in A[j]]
        for i in range(n):
            if i==j or A[i][k]==0: continue
            v=A[i][k]
            A[i]=[(x-v*y)%P for x,y in zip(A[i],A[j])]
        piv.append(k);j+=1
        if j==n: break
    return A,piv

def build(A,B):
    d=A-1;r=d*(B-1)
    gap=[1,d,d-1]+[d]*(B-3)
    b=[0]
    for g in gap[:-1]: b.append(b[-1]+g)
    reps=[None]*r
    oth={}
    cell=[[] for _ in range(r)]
    for a in range(A):
        for j in range(B):
            cell[(a+b[j])%r].append((a,j))
    for j in range(B):
        for a in range(gap[j]):
            l=(a+b[j])%r
            assert reps[l] is None
            reps[l]=(a,j)
    for l,c in enumerate(cell):
        assert 1<=len(c)<=2 and reps[l] in c
        if len(c)==2: oth[l]=next(x for x in c if x!=reps[l])
    D=sorted(oth);H=A+B-1
    assert len(D)==H
    M=[[0]*H for _ in range(A+B)]
    for j,l in enumerate(D):
        a,k=oth[l];u,v=reps[l]
        M[a][j]+=1;M[A+k][j]+=1
        M[u][j]-=1;M[A+v][j]-=1
    aug=[row+[int(i==j) for j in range(A+B)] for i,row in enumerate(M)]
    R,piv=rr(aug)
    pv=[k for k in piv if k<H]
    assert len(pv)==H-1
    free=next(j for j in range(H) if j not in pv)
    Fv=[0]*H;Fv[free]=1
    for i,j in enumerate(pv): Fv[j]=-R[i][free]%P
    factor=pow(Fv[D.index(2*d)],-1,P)
    Fv=[x*factor%P for x in Fv]
    support={1,d,2*d,2*d+1}
    assert {l for l,x in zip(D,Fv) if x}==support
    assert [Fv[D.index(l)] for l in (1,d,2*d,2*d+1)]==[P-1,1,1,P-1]
    F=[[0]*B for _ in range(A)]
    for l,x in zip(D,Fv):
        a,j=oth[l];u,v=reps[l];F[a][j]=x;F[u][v]=-x%P
    expected={(1,0):P-1,(0,1):1,(d,0):1,(d-1,1):P-1,
              (d-1,2):1,(0,3):P-1,(d,2):P-1,(1,3):1}
    assert {(a,j):F[a][j] for a in range(A) for j in range(B) if F[a][j]}==expected
    def solve(mode,k):
        row=[0]*(A+B);rhs=[0]*r
        if mode in ('a','b'):
            j=2 if mode=='a' else 0
            for a in range(A):
                z=-F[a][j];row[a]+=z;rhs[(a+b[j]+k)%r]+=z
        else:
            a=1
            for j in range(B):
                z=-F[a][j];row[A+j]+=z;rhs[(a+b[j]+k)%r]+=z
        for l,z in enumerate(rhs):
            a,j=reps[l];row[a]-=z;row[A+j]-=z
        # Gauge earlier free coordinate to zero; all missing derivative values gauge independent.
        v=[0]*H
        for i,j in enumerate(pv):
            v[j]=sum(R[i][H+t]*row[t] for t in range(A+B))%P
        assert all((sum(x*y for x,y in zip(M[i],v))-row[i])%P==0 for i in range(A+B))
        return dict(zip(D,v))
    return d,r,D,support,solve

def check(A,B):
    d,r,D,S,solve=build(A,B)
    rowsM=list(range(2,d))
    rowsN=[0]+[j*d for j in range(3,B-1)]
    lsp=d+1;fsp=3*d+2
    if B>A:
        colsM=[n*d+1 for n in range(3,d+1)]
        colsN=(list(range(2,d))+list(range(d+1,2*d)))[:B-3]
    else:
        colsM=[n*d+1 for n in range(3,d)]+[0]
        colsN=list(range(d+1,2*d))[:B-3]
    rows=rowsM+rowsN+[lsp];cols=colsM+colsN+[fsp]
    assert len(rows)==len(cols)==len(D)-4
    assert set(rows)==set(D)-S and not set(cols)&S
    assert len(set(cols))==len(cols) and max(cols)<r
    bymode={(p,k):solve(p,k) for p in 'abc' for k in {(l-f)%r for l in rows for f in cols}}
    def coeff(p,l,f): return bymode[p,(l-f)%r][l]
    for l in rowsN:
        for f in colsM+[fsp]: assert all(coeff(p,l,f)==0 for p in 'abc')
        for f in colsN:
            assert coeff('a',l,f)==0
            assert coeff('b',l,f)==(P-1 if f<d else 0)
            assert coeff('c',l,f)==P-1
    for l in rowsM:
        assert all(coeff(p,l,fsp)==0 for p in 'abc')
        for f in colsM:
            assert coeff('a' if f else 'b',l,f)==P-1
    assert [coeff(p,lsp,fsp) for p in 'abc']==[0,0,1]
    # Optional concrete modular derivative rank, literal same amplitude per mode.
    rng=random.Random(A*10000+B)
    for attempt in range(1,20):
        amp={key:rng.randrange(P) for key in bymode}
        mat=[[sum(amp[p,(l-f)%r]*coeff(p,l,f) for p in 'abc')%P for f in cols] for l in rows]
        _,pa=rr(mat)
        if len(pa)==len(rows): break
    assert len(pa)==len(rows)
    print("PASS",A,B,"r",r,"normal_dim",len(D),"derivative_rank",len(pa),"attempt",attempt)

for A in range(4,10):
    for B in range(max(A,6),2*A-1):
        check(A,B)
print("PASS all exact finite symbolic sanity cases")
```

Actual exit code 0, 30 exact parameter sanity cases:
```
PASS 4 6 r 15 normal_dim 9 derivative_rank 5 attempt 1
PASS 5 6 r 20 normal_dim 10 derivative_rank 6 attempt 1
PASS 5 7 r 24 normal_dim 11 derivative_rank 7 attempt 1
PASS 5 8 r 28 normal_dim 12 derivative_rank 8 attempt 1
PASS 6 6 r 25 normal_dim 11 derivative_rank 7 attempt 1
PASS 6 7 r 30 normal_dim 12 derivative_rank 8 attempt 1
PASS 6 8 r 35 normal_dim 13 derivative_rank 9 attempt 1
PASS 6 9 r 40 normal_dim 14 derivative_rank 10 attempt 1
PASS 6 10 r 45 normal_dim 15 derivative_rank 11 attempt 1
PASS 7 7 r 36 normal_dim 13 derivative_rank 9 attempt 1
PASS 7 8 r 42 normal_dim 14 derivative_rank 10 attempt 1
PASS 7 9 r 48 normal_dim 15 derivative_rank 11 attempt 1
PASS 7 10 r 54 normal_dim 16 derivative_rank 12 attempt 1
PASS 7 11 r 60 normal_dim 17 derivative_rank 13 attempt 1
PASS 7 12 r 66 normal_dim 18 derivative_rank 14 attempt 1
PASS 8 8 r 49 normal_dim 15 derivative_rank 11 attempt 1
PASS 8 9 r 56 normal_dim 16 derivative_rank 12 attempt 1
PASS 8 10 r 63 normal_dim 17 derivative_rank 13 attempt 1
PASS 8 11 r 70 normal_dim 18 derivative_rank 14 attempt 1
PASS 8 12 r 77 normal_dim 19 derivative_rank 15 attempt 1
PASS 8 13 r 84 normal_dim 20 derivative_rank 16 attempt 1
PASS 8 14 r 91 normal_dim 21 derivative_rank 17 attempt 1
PASS 9 9 r 64 normal_dim 17 derivative_rank 13 attempt 1
PASS 9 10 r 72 normal_dim 18 derivative_rank 14 attempt 1
PASS 9 11 r 80 normal_dim 19 derivative_rank 15 attempt 1
PASS 9 12 r 88 normal_dim 20 derivative_rank 16 attempt 1
PASS 9 13 r 96 normal_dim 21 derivative_rank 17 attempt 1
PASS 9 14 r 104 normal_dim 22 derivative_rank 18 attempt 1
PASS 9 15 r 112 normal_dim 23 derivative_rank 19 attempt 1
PASS 9 16 r 120 normal_dim 24 derivative_rank 20 attempt 1
PASS all exact finite symbolic sanity cases
```
