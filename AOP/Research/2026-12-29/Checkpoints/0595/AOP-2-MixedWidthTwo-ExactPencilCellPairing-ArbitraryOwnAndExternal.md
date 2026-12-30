# Exact mixed width-two tangent theorem by physical pencil cell pairing

30 December 2026 JST. New elementary PAPER theorem. For shape A×C^2×Cspace with vector dimensions a and C, p genuine OWN marks with all A,2,C tangent directions and q additional generic simple A⊗C radial points whose contribution is full C² in the middle axis, exact mixed tangent rank is expected whenever 2<=p<=min(a,C). No lower width or q gate. Cases p=0 and p=1 exact formulas included. This is a true local mixed theorem, not by itself a split theorem for arbitrary three-factor parent critical ranks. Useful for fractional local width2 density p=2n+1 within p<=a. No Lean.

## 1. Exact mixed conormal and coordinate pencil

Let W=A⊗C^2⊗Cspace. A dual tensor is a pair of a×C matrices T0,T1. Choose p actual own points
    e_i⊗(1,lambda_i)⊗f_i, i=1,...,p,
where e_i and f_i are coordinate basis, lambda_i distinct. This is generic own first/last labels up to independent GL because p<=min(a,C); middle lambda generic. Own B-arm imposes T0(i,i)=T1(i,i)=0. Own A-arm imposes (T0+lambda_i T1)(j,i)=0 all j; own C-arm (T0+lambda_i T1)(i,k)=0 all k. Hence exact own conormal cells:
- indices i,j<=p: both coeff zero. Diagonal radial constraints, offdiagonal two distinct lambda equations.
- first index i<=p, last k>p: one scalar times fixed pencil vector v_i=(-lambda_i,1).
- first u>p, last j<=p: one scalar times v_j.
- both u>p,k>p: arbitrary two-dimensional pencil vector.
Its dimension
    D=p(C-p)+(a-p)p+2(a-p)(C-p)=2aC-p(a+C).
Each additional simple external A⊗C mark x⊗z contributes actual two independent axis tests (one on each T0,T1), i.e. one pencil-vector evaluation T(x,z)=sum x_u z_k T(u,k) in C² must vanish. External q marks may be chosen in sequence to exhibit rank, then generic rank open in actual factor coordinates. Want remaining conormal max(0,D-2q).

## 2. Full physical pairs when p>=2

Construct sequence of external pure marks, each removing exactly two residual scalar variables until possible final singleton. This is constructive rank witness, no generic arbitrary row constraint.

First kill every ext×ext cell by choosing x=e_u,z=f_k; its full C² variable removed, two conditions independent.

For each external C column k>p, the p remaining own-row scalar vars have directions v_1,...,v_p. Pair own indices i,j distinct; choose x=e_i+e_j,z=f_k. Evaluated vector is exactly two vars v_i,v_j, independent (distinct lambda). Thus these two scalars forced zero. If p even, pair all. If p odd>=3, reserve ONE prescribed leftover own index in each ext column, pair all others (even count). Similarly for each external A row u>p, pair own-column vars by x=e_u,z=f_i+f_j, leave one prescribed leftover per row only if p odd.

If p even, done (all variables removed in double steps). If p odd, only one scalar in each external column and one each external row remains. Choose leftover own index labels beforehand so for every pairing below two intended v's distinct (p>=3 suffices, indeed two distinct labels enough). Pair two different leftover external columns k,l using distinct leftover own labels i,j. Take x=e_i+e_j,z=f_k+f_l. Of the four cells only (i,k),(j,l) remain; off-pair cells already killed by earlier column pairs. Thus evaluation on residual space two independent directions, rank2, exactly clear both. Similarly pair two leftover external A rows u,v with different own-column labels i,j and x=e_u+e_v,z=f_i+f_j. Again off-pair cells killed previously. If one column leftover and one row leftover remain, use x=e_i+e_u,z=f_k+f_j (i,j distinct own labels). Cells (i,j) zero by own, (u,k) zero by ext×ext earlier, so two intended leftover scalar directions independent. If only one unpaired variable overall remains, one final pure coordinate evaluation clears it (rank1).

These pairings always possible: pair columns in arbitrary pairs, rows in arbitrary pairs, then if both counts odd pair their final leftovers together, if exactly one total odd leave its singleton. Assign own label1 to first, label2 to second for each pair (including cross pair); all individual column/row initial pairings simply exclude its chosen leftover. Because odd p>=3, p-1 even and nonnegative, no reused variable. Distinct lambda makes actual v_i,v_j basis C². Thus the sequence has exactly floor(D/2) actual independent double constraints and possible single last one. For q<=floor(D/2) take first q; else fill then arbitrary extra labels. Every step rank exactly min(2, remaining dimension) on actual prior residual space, so conormal max(0,D-2q). This proves nonempty rank witness for actual mixed tangent span with true pure external marks, not arbitrary linear rows. All own/external parameters generic irreducible, expected max rank lower/upper by count; nonzero minor implies generic result. If desired external pure labels distinct and independent of own, perturb generic while preserving rank-open even if some coordinate witnesses coincide.

## 3. p=0 and p=1 exact formula

p=0: own conormal full two matrices; q pure A⊗C tests each component, independent generic up to aC, so conormal 2 max(0,aC-q)=max(0,2aC-2q).

p=1: all own-row and own-column scalar vars share one pencil direction. Change middle basis so this direction equals first component. Exact conormal decomposes as first matrix arbitrary except own (1,1) zero (dimension aC-1), second matrix ext×ext only (dimension (a-1)(C-1)). Each outside pure x⊗z imposes one scalar evaluation on each space independently. Generic q pure evaluation covectors span each restricted dual up to its dimension (pure marks span full A⊗C, hence each quotient; choose basis witnesses). Both nonempty opens in common external tuple meet. Exact conormal
    max(0,aC-1-q) + max(0,(a-1)(C-1)-q).
Not generally equal naive max(0,D-2q) between the two thresholds. No p=1 mixed nondefectivity assertion hidden. If p>min(a,C) this coordinate proof does not apply.

## 4. Use in larger split, and precise limitation

If parent middle axis splits into width2 blocks, each block gets p genuine own points and all other parent points contribute external simple A⊗C radial fibers across that block. When p in [2,min(a,C)], the corresponding exact generic mixed conormal dimension is max(0,2aC-p(a+C)-2(r-p)) = max(0,2(aC-r)-p(a+C-2)). This holds simultaneously on all width2 blocks by irreducible common factor tuple: for each block own and external label parameters unconstrained and projection/basis independent; each rank-open nonempty separately and finite intersection. Rank of split parent then sum of those block bounds; it proves expected parent only when all block room signs agree (or with separately proved transverse coupling). For local half density p=2n+1 this gives true mixed rank without size gates, provided p<=min(a,C). No inference to arbitrary fractional parent ranks or mixed-sign repair. The similar width1 case is elementary, and parent-audited cyclic integer radial density proof extends with additional outside pure radial fibers by same quotient/grid geometry. Further mixed-sign transfer remains real work.
