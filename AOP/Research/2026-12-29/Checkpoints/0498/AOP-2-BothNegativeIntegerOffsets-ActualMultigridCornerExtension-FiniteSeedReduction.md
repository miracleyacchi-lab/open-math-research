# Both-negative integer offsets: exact multigrid corner extension to a finite set of seeds

30 December 2026 JST. This proves an actual tangent-rank recurrence with an explicit finite seed obligation, not an unconditional closure of the offset strips. No rank computations or old H3 changes. All factors and perturbations below are over C, so all nonzero rational minor conditions are ordinary characteristic-zero algebraic rank opens.

## 1. Exact statement and finite dispatcher

Let a=t+A with integers t,A>=2, and fix positive integer offsets s,s'. For an old format (a,b,c), put r=tb-s=Ac-s'>0. Suppose
    t s + A s' >= A t (a-2).                                  (1)
Write P=a-2. Define the ordinary relation capacities per new C-column and B-row:
    C0=A(t-1),   B0=t(A-1).
By (1) at most one of s<C0 and s'<B0 occurs. Choose D>=1 as follows.
* If s>=C0 and s'>=B0, D=1 is enough.
* If s'<B0, put e=A(B0-s') and u=s-C0. Then e<=t u and u>0. Choose D>=1+ceil(e/t).
* If s<C0, transpose B,C, t,A, s,s' throughout the preceding rule: put e=t(C0-s), u=s'-B0, and choose D>=1+ceil(e/A).

Put p=A D, q=t D, R=AtD. Assume
    b >= s(t q+1),   c >= s'(A p+1).                           (2)
If the actual r pure-point tangent span in C^a⊗C^b⊗C^c is independent (dimension r(a+b+c-2)), then the actual r+R pure-point tangent span in
    C^a⊗C^(b+p)⊗C^(c+q)
is independent. The offsets are unchanged:
    r+R=t(b+p)-s=A(c+q)-s'.
The expected conormal deficit is
    abc-r(a+b+c-2)=s c+s' b-rP.
Its increment is s q+s' p-RP>=0 by (1). Every assertion here is about the true pure-point tangent image.

Consequently, for fixed a,t,A,s,s' satisfying (1), the whole affine line of sufficiently large widths satisfying tb-Ac=s-s' reduces to at most gcd(t,A) D finite seed formats: along the integer affine line the primitive increment is (A/g,t/g), g=gcd(t,A), while this theorem uses gD such increments. Take the first positive compatible pair in each residue class satisfying (2), and any intended sorted or format condition preserved thereafter. If each such seed has independently proved actual tangent independence, all later pairs do too. Their existence is NOT asserted; this is a genuine finite reduction, not a certificate of those seeds.

For actual floor r with positive bounded offsets at an integer limiting density, the large-width necessary sign condition is exactly (1), since c=(tb+s'-s)/A and the expected deficit is b(st/A+s'-tP)+s[(s'-s)/A+P]. A line with negative leading coefficient cannot supply arbitrarily large critical floors. If the leading coefficient vanishes and both offsets are positive, that constant is positive: substitute s'=tP-st/A to obtain (sa/A)(P-s/A)>0.

## 2. Joint free cross-coker coefficient lemma from actual pure chains

Let W=C^a, and let H_1,...,H_m be pairwise distinct codimension-k subspaces of W, with k>=2. Let E=C^N and R=kN-d with d>=1. If N>=d(km+1), then there is a nonempty generic open of actual R pure points x_i⊗y_i in W⊗E such that, for every h, their images in (W/H_h)⊗E are independent and, writing F_h for their cokernel of dimension d, the single map
    E -> direct_sum_h Hom(W/H_h,F_h),
    v -> (xbar -> [xbar⊗v])_h                                  (3)
is surjective. These are simultaneous true projection maps of one pure tuple, not separate independent quotient models.

Proof first for d=1. Take a chain of N coordinate axes e_1,...,e_N. Place k-1 pure labels x⊗e_j on each axis, where their W-span T_j has dimension k-1 and projects injectively modulo every H_h. Add one link label z_j⊗(e_j+e_{j+1}) per adjacent pair. Count kN-1. For a fixed h, the local annihilator on coordinate j is the line spanned by a nonzero covector ell_{h,j} in H_h^perp∩T_j^perp. This line exists precisely because the local projections have rank k-1. Choose links so both adjacent covector evaluations of each h are nonzero. Then its total conormal is one-dimensional, with coefficient tuple (u_{h,j} ell_{h,j})_j, all u nonzero, and recurrence
    u_{h,j+1}=-u_{h,j} ell_{h,j}(z_j)/ell_{h,j+1}(z_j).
The link equations have rank N-1 on the N local scalars, proving exact projected independence.

We choose local marks and links so the coordinate columns
    (u_{h,j} ell_{h,j})_h in direct_sum_h H_h^perp
span this entire space of dimension km. Start at an arbitrary admissible coordinate with u_{h,1}=1. Given any proper span of selected earlier columns, some component H_h^perp has a vector outside it. Choose such a covector ell in a nonempty open of that component, avoiding all the other H_g^perp and every earlier covector line. These are proper subspaces because the H_g are pairwise distinct of equal codimension and k>=2. Choose the next T_j of dimension k-1 inside ker ell generically. It is disjoint from every H_g: inside the (a-1)-space ker ell, the intersection H_g∩ker ell has dimension a-k for g=h and a-k-1 for g≠h. The generic disjointness dimension inequalities hold in both cases. Thus ell_{h,j}=ell and all other new ell_{g,j} are not proportional to ell. Choose the preceding link vector tending to a vector on ker ell while avoiding the zero hyperplanes of all old covectors and other new covectors. Such a vector exists because none of those forms is proportional to ell. For each nearby actual link all evaluations are nonzero; the recurrence makes only u_{h,j} tend in magnitude to infinity, with all other component amplitudes bounded. The new column after scalar normalization tends to the vector supported in component h with entry ell, outside the old selected span. For a sufficiently close finite link the new column therefore increases rank. The previous columns remain unchanged because the recurrence is forward. Iterate until the full direct sum is spanned. This takes at most km additional coordinates after the initial coordinate. Extra coordinates may be appended with arbitrary valid marks and links, retaining the previous span.

For d>1, partition N axes into d chains each of length at least km+1 and take their direct sum, using the construction above per chain. The total number of labels is kN-d. Each F_h^* has one conormal line per chain. The surjectivity of (3) is exactly the column-span assertion on each chain because the conormal basis for that chain has coefficients u_{h,j}ell_{h,j}. Distinct chains provide independent coordinates in each F_h. This proves (3). Both projected full rank and the surjectivity in actual rational cokernel charts are Zariski-open conditions in the product of all pure-factor parameters. The witness proves that this joint open is nonempty. In particular it can intersect any other nonempty generic rank opens in a larger actual tuple space. This last assertion uses irreducibility of the product of vector spaces, not independent construction of arbitrary radial subspaces.

## 3. Literal new corner and all its dependency columns

Denote the old factors by W,B,C and the added ones by B_1,C_1. Partition B_1 into D blocks of A coordinate rows and C_1 into D blocks of t coordinate columns. In each corresponding diagonal block put one genuine mark
    x_ij⊗e_i⊗f_j
per cell, x_ij generic in W. No marks in off-diagonal blocks. The total R=AtD marks are literal.

For any new row i define V_i=span{x_ij: j in its own block}, dimension t. For any new column j define H_j=span{x_ij: i in its own block}, dimension A. All H_j are pairwise distinct, all V_i pairwise distinct. For an offblock cell (k,l), V_k and H_l are complementary subspaces of W, since their defining W-labels are independent generic tuples from distinct blocks. The following further finite condition holds on a nonempty common open: for a source cell (i,j) and different row k in its own block, and for every l in a different block, write the projection onto V_k along H_l as
    P_(V_k//H_l)(x_ij)=sum_h a_h x_kh.
At least one coefficient a_h with h≠j is nonzero. One may require all the coefficients nonzero: for any individual instance, x_ij is an independently variable vector not used in V_k or H_l, so any specified projection coordinate is a nonzero linear form on x_ij. All finite rank/nonzero opens therefore intersect. Impose also the transposed condition, with B,C reversed. Likewise all projected source vectors x_ij modulo V_k for k≠i in the same block, and modulo H_l for l≠j in the same block, are nonzero generically.

Use the A/full W-arm at every new mark, B-direction arms along all new e_k except its own, and C-direction arms along all new f_l except its own. This is an actual independent tangent parameterization at each mark after removing the radial duplication. At every occupied cell the A-arm spans W. At every offblock cell (k,l), the t C-arms from marks on row k give V_k and the A B-arms from marks on column l give H_l; their sum is direct full W. These are all the core pivot columns. All remaining core columns are B/C arms within the same block and have one exact relation each:
    B(i,j;k): x_ij⊗e_k⊗f_j minus the A-arm with W vector x_ij at (k,j), k≠i;
    C(i,j;l): x_ij⊗e_i⊗f_l minus the A-arm with W vector x_ij at (i,l), l≠j.
They form a basis of the entire core kernel, because all pivot columns just specified are independent, span the full corner, and each remaining column has coefficient 1 on its own relation. Per new row k there are B0=t(A-1) B-relations; per new column l there are C0=A(t-1) C-relations, all originating within its own block. Total kernel dimension R P, also obtained by parameter count R(a+p+q-2)-a p q (using R(p+q)=a p q).

## 4. Old tuple and true initial cross cokernels

Choose the old r labels generically. Their tangent independence is a nonempty open by the hypothesis of the theorem. Separately, project their W⊗B radial points modulo each H_l (codimension t) and their W⊗C radial points modulo each V_k (codimension A). Section 2 and the width gates (2) give a simultaneous nonempty open for each of the two joint coefficient maps. Each property is a nonempty open in the same full actual old W,B,C parameter product: the chain witness for B places no restrictions on the independent old C parameters, and conversely for C. The projections H_l,V_k are fixed from the chosen generic new W-labels. Hence both coefficient opens intersect old tangent independence. In particular the same old W vectors are used for both sides; no independent replacing of them.

At the full block-diagonal tuple, the old core and new core lie in disjoint ambient summands. Cross B_old×C_new decomposes by new columns l. Its actual tangent rows consist of the old radial W⊗B span in each column (rank r) and H_l⊗B from new B-arms (rank A b). Their intersection is zero because old radial labels project independently modulo H_l. Its actual coker F_l has dimension t b-r=s and joint maps B→direct_sum_l Hom(W/H_l,F_l) onto, as in (3). Cross B_new×C_old similarly has coker G_k of dimension A c-r=s' per new row k and joint maps C→direct_sum_k Hom(W/V_k,G_k) onto. All cross generator columns here are physically distinct from occupied/offblock core pivots (old and new transversal arms vary separate axes). They are independent in their respective summands. Thus the ONLY dependency space of the whole baseline tuple is the corner relation kernel from §3. All cokernel projections used below are true quotients of the tangent span at this baseline.

## 5. First-order external perturbation and arbitrary relation evaluations

For each new cell (i,j) independently use B factor e_i+epsilon d_ij and C factor f_j+epsilon w_ij with d_ij in old B, w_ij in old C. The old tuple is fixed. In a B-relation use arm velocity e_k+epsilon d_kj so the exact difference from its occupied A-arm is
    epsilon x_ij⊗(e_k+epsilon d_kj)⊗(w_ij-w_kj).
In a C-relation use velocity f_l+epsilon w_il, giving the analogous formula. These chosen velocities, together with old directions, remain bases modulo the actual radial lines; at zero they already do. The first external derivative on true core relations is therefore
    B(i,j;k) -> [x_ij⊗(w_ij-w_kj)] in G_k,
    C(i,j;l) -> [x_ij⊗(d_ij-d_il)] in F_l,                     (4)
zero in the opposite cross side and in the old/core quotients at this derivative order.

We can prescribe the entire matrix of (4) arbitrarily, independently per target row k or column l. For row k take the projected coefficient maps w_kj to G_k zero, and prescribe the map w_ij to G_k on the single nonzero projected vector x_ij (for i≠k) as desired. These are separate cells, and each w has freely prescribed maps to all target rows by §2. For each column l, do precisely the analogous thing with d_il zero as map to F_l and individual d_ij evaluations on x_ij. All these are simultaneously possible by the true joint onto maps in §4, and the d,w parameters are independent. If both s>=C0 and s'>=B0, choose both matrices full column; the ordinary first-order Schur rank lemma immediately proves the theorem (choose sufficiently small finite epsilon). The old/core and cross pivot columns are independent at zero, so their minors persist. A relation derivative full column on their quotient means the total enlarged physical tangent rank is full column after the perturbation.

We now treat s'<B0; the opposite case is the literal transposition.

## 6. Cyclic allocation of excess relations to free cross-coker rows

Here all C-relations fit injectively in F_l, leaving u=s-C0 dimensions per column l. Choose their images to be a coordinate C0-subspace using (4). For each row k choose s' of its B-relations to form a fixed coordinate basis of G_k, and all the other B0-s' relation columns to have zero image in G_k. Hence the kernel of the first derivative (4) is exactly these coordinate B-relations; there are e=A(B0-s') of them per block. Other cokernel components, such as the old-core cokernel, are unused.

Assign each of these e distinct relations in a given block alpha bijectively to e different columns in OTHER blocks, using the same schedule up to a cyclic translation for all alpha. This is possible with at most u relations arriving in any target column: choose e distinct pairs (delta,j), delta∈{1,...,D-1}, j∈{1,...,t}, with the number of pairs per j either floor(e/t) or ceil(e/t). This is possible because D-1>=ceil(e/t). Send a relation at block alpha to column j in block alpha+delta modulo D. Each target column receives at most ceil(e/t)<=u relations, and at most one from any single origin block. At each target column prescribe an independent coordinate vector in its unused u-space for each arriving relation. We next implement these columns physically; no claim that arbitrary cross matrices are independently available without the proved coefficient-map freedom.

## 7. Exact inner tilt and mixed derivative across different grids

Introduce another scalar eta and let the INTERNAL new C factor of mark (i,j) be
    c_ij(eta)=f_j+eta gamma_ij,
where gamma_ij is a linear combination only of columns in other blocks. Keep all internal B factors e_i. The full external factors are e_i+epsilon d_ij and c_ij(eta)+epsilon w_ij. The actual core independent pivots from §3 stay a basis of the full corner for nearby eta. Use their rational inverse to correct any core relation as eta varies, obtaining a rational kernel basis normalized by its original remaining-column coordinates. More explicitly for a B-relation the two primary terms are its physical B-arm with velocity e_k+epsilon d_kj and its A-arm at (k,j); at epsilon=0 their difference is exactly eta x_ij⊗e_k⊗(gamma_ij-gamma_kj). Its first derivative in eta is supported entirely in OFFBLOCK cells. The first-order core correction at each such cell (k,l) is unique in the fixed pivot basis W=V_k⊕H_l.

For the coefficient Delta_gamma=gamma_(ij,l)-gamma_(kj,l), decompose
    x_ij=sum_h a_h x_kh + H_component
using that actual complementary splitting. Subtract Delta_gamma sum_h a_h times the C-arms of row k marks toward f_l, and the required linear combination of B-arms of column l marks toward e_k for the H_component. These are just the true offblock pivot columns. Prolong the chosen offblock C-arm velocities f_l and B-arm velocities e_k into the external perturbation as fixed constant vectors; they are valid actual velocities and along with all other columns still give the true tangent span. (The B-relation and C-relation velocities used within occupied grids can differ from these; they are distinct column positions.)

We compute the mixed derivative into cross B_old×C_new at the baseline. Before the offblock correction, the primary relation difference is exactly
    x_ij⊗(e_k+epsilon d_kj)⊗[eta(gamma_ij-gamma_kj)+epsilon(w_ij-w_kj)].
Its epsilon*eta term at column l is Delta_gamma x_ij⊗d_kj. The true V_k correction contributes -Delta_gamma sum_h a_h x_kh⊗d_kh, while the H_l correction has no B_old derivative (B-arm velocity e_k fixed) in this cross. Modulo H_l⊗B and old radial rows, x_ij projects as sum_h a_h x_kh. Hence the exact derivative of the first external relation map with respect to the internal tilt, in F_l, is
    Delta_gamma sum_h a_h [x_kh⊗(d_kj-d_kh)].                 (5)
At h=j the summand vanishes. No unproved independent source relation is used: (5) is the derivative of the rationally corrected true core relation, and the offblock corrections were determined by the actual core pivot inverse. Derivatives of its correction coefficients beyond first eta-order do not enter (5).

For clarity concerning moving cokernels, at epsilon=0 and variable eta all actual baseline core and the two cross spaces still lie in their separate tensor summands. Each cross rank is unchanged generically by the nonzero maximal baseline minors; it cannot exceed the same count of independent cross columns. The below-cross B_new×C_old subspace is in fact unchanged by eta (its new C-arms use W and internal B factors), and movement of the B_old×C_new quotient cannot produce a contribution from that other summand. The B-relation's B_old×C_new derivative at eta=0 is identically zero even before projection. Thus its derivative in this moving quotient is exactly (5), with no extra quotient-chart term in F_l. Any derivative in below-cross or already used F_l directions can be ignored after the first-order pivot elimination. This is precisely the legitimate next Schur complement.

## 8. Physical realization of the sparse mixed repair

Fix a target column l and a distinct origin block alpha assigned one residual B-relation B(i,j;k). Set all gamma coefficients toward that l from alpha zero except gamma_(ij,l)=1. At this target l set all d coefficient maps of alpha zero except one cell (k,h), where h≠j has a_h nonzero for the projection in (5). Such an h exists by the common generic corner open from §3. Using the actual free joint map for d_kh, prescribe its evaluation on the nonzero projected x_kh modulo H_l so -a_h[x_kh⊗d_kh] equals this relation's assigned unused vector in F_l. In fact x_kh∈V_k and V_k∩H_l=0. This gives (5) exactly the desired vector.

It gives zero (5) for every other B-relation of alpha: a nonzero gamma difference requires source column j and source row i or target row i. For target row other than k all its d maps vanish. For target row k≠i the only nonzero gamma difference is source i at column j, the designated relation. In particular other target rows, or source columns, do not accidentally add a row. There is at most one assigned relation for any fixed (origin block alpha,target column l), so this specialization is unambiguous.

The ordinary C-relations arriving at l were only from its OWN block. Their d maps from §5 are independent of these maps for other origin blocks. The new assignment therefore leaves their original first-order pivot images untouched. The ordinary B-relations' first derivative uses only w, also unchanged. Repeat for all (alpha,l); even if a single d cell is used with many target columns, its maps to those columns can be freely and simultaneously prescribed by (3). The gamma coefficients toward different target columns are actual independent internal entries, and distinct origin blocks use disjoint marks. For all unassigned pairs set the cross maps and gamma coefficients zero. This yields one actual global choice of shifts, not separate per-relation witnesses incompatible with one another.

Consequently, in the first external derivative's kernel chosen in §6, formula (5), projected modulo the first external pivot image, sends every residual basis relation to its designated independent unused F_l vector. It is injective. Standard finite-dimensional Schur complement in eta now shows that the first external relation map has full column rank for some sufficiently small nonzero eta. Fix such a finite eta, so the actual cross ranks and core ranks still hold. Apply the same Schur complement in epsilon to the total actual tangent columns, with old/core and cross pivots as above. Since the first external relation map is injective on the entire corner relation kernel, the enlarged tangent sum is independent for sufficiently small finite epsilon. Equivalently a nonzero polynomial minor exists in the actual pure-factor coordinates; generic rank is independent.

The argument for s<C0 uses the exact transposition of B,C, t,A, s,s', p,q and internal B tilt. Thus no relative size assumption on t,A is needed. This completes the proof of the conditional recurrence.

## 9. Exact remaining obligations and limits

This is a new actual rank propagation theorem for any fixed both-negative integer-offset family satisfying the asymptotic floor sign. The finite seeds can be taken at concrete dimensions using §1 and (2), and must still be proved independent; a finite computation is not automatically a proof until actual inputs, rank and verification are supplied. We have not asserted their existence or performed a seed scan. The width bound is polynomial but can be large and is not intended as an optimal computational cutoff.

No use is made of a generic independently invented subspace map: the main new device is the actual pure-chain conormal lemma, and all cross shifts as well as both perturbation orders use that exact common radial geometry. The arithmetic count alone does not imply independent tangent span without the finite seed. There is no implication for arbitrary non-integer slopes, the half-offset strips, the full AOP conjecture, or H3 Lean acceptance from this note.
