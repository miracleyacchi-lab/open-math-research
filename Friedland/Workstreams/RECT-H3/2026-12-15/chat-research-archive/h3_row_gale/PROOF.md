# RECT-H3: arbitrary-width row-Gale formulas, complete pure two-arm rank, and owner-deletion boundary

2026-12-15 JST. Partial continuation, NOT unrestricted H3. The immediate predecessor friedland_h3_exact_pencil_nested_20261215.zip was read from the local workspace. Earlier arbitrary-width paper friedland_h3_general_width_PROOF.md (2026-12-13; Library id libfile_fde3_f-046485e707b081919a6679e59356d04f_d793ecd50af08191a0a41d7e23b43661) was reread in full, particularly its Appendix on the Euclidean-pole three-dimensional pure two-arm core. We explicitly identify this retained dependency rather than claim a new proof of that core. Previous local quiver/rectangle reflection manuscript also inspected. Exact official target:
https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3
No Lean check/upstream submission, no claim of exhaustive historical audit or priority.

## 1. Mixed notation and row-Gale reduction for every parameter

Work over C. Dimensions (A,B,C)=(d,y,z), all positive. A full owner at (a,b,c) contributes all three affine tangent arms. Let p full owners, beta-p independent additional B-only arms, gamma-p independent additional C-only arms, q independent additional A-only arms. Thus beta,gamma include the owner arms, alpha=p+q is total A-arm count. p<=min(beta,gamma), and all freely variable factors are generic except for the required ties within each owner. Write [u]_+=max(0,u). Expected span count is d alpha+y beta+z gamma-2p, not necessarily attained.

Let W subset A* tensor C* be the annihilator of the beta actual decomposable pairs a_i tensor c_i of the B arms. All rows of a dual tensor are in W, and
    K=dim W=[dz-beta]_+.
Independence of generic decomposable scalar conditions up to the dimension follows by a coordinate-product witness.

The remaining conditions are restrictions on the map F:B -> W. For each C-arm B-vector b_j, require F(b_j) to lie in S_j=ker(ev_{a_j}:W -> C*), with the additional ev_{c_j}=0 on S_j if j is an owner. For each additional A-arm B-vector b'_k, require F(b'_k) to lie in T_k=ker(ev_{c'_k}:W -> A*). These are actual subspaces inside the SAME W, not unrelated generic subspaces. Their dimensions are exactly
    O=[(d-1)(z-1)-beta+1]_+  (owner S_j),
    C0=[(d-1)z-beta]_+       (non-owner S_j),
    A0=[d(z-1)-beta]_+       (T_k).
Proof: impose the indicated row evaluation(s) first and quotient A and/or C by the fixed directions. In an owner row the one corresponding original rank-one condition is redundant, leaving beta-1 scalar conditions; the other cases leave beta conditions. Independent generic projected products achieve the expected scalar rank by the same witness. For each individual row its other factors can be varied freely while fixing the quotient-defining vector(s). Finitely many nonempty rank opens meet on the common irreducible factor space.

Set N=gamma+q, and list these N row-restriction subspaces as L_1,...,L_N, attached to B-vectors v_1,...,v_N. The B-vectors are generic independently of W,L_i, since the original B factors never enter the B-arm scalar tests defining W. Let
    S=p O+(gamma-p)C0+q A0.
If N<=y, the B-vectors can be normalized to N basis vectors, and the exact generic codimension is
    (y-N)K+S.                                               (1)
This is an arbitrary-width formula for every profile satisfying the single independent-row inequality, including saturation, overownership and slack.

If N>y, let V:C^N -> B be the concatenated surjective B matrix and let G be an N-by-(N-y) matrix of a basis of its kernel. Write g_i for its rows. A map F:B->W corresponds exactly to its value tuple (w_i=F(v_i)) in direct sum L_i such that
    sum_i g_i tensor w_i=0.
Indeed the linear map C^N -> W defined by the tuple descends precisely when it vanishes on ker V. Thus the exact residual codimension for EVERY N>y is
    S - dim(sum_i span(g_i) tensor L_i).                    (2)
The g_i are generic lines (represented by a generic N-by-(N-y) matrix) independent of the L_i arrangement, since the generic kernel of V is a generic subspace. The L_i themselves are correlated within W. Consequently (2) is an exact constrained Gale reduction, NOT permission to invoke formulas assuming independent generic L_i.

## 2. Exact rank for one excess label, and higher-width gluing

Suppose N=y+1. A generic relation has every coefficient nonzero. Formula (2) is therefore exactly S-dim(sum_i L_i). The following two simple arbitrary-width conditions force the latter span to be W:
    q>=2 and beta<=d(z-2),                                 (3a)
or  gamma-p>=2 and beta<=(d-2)z.                            (3b)
For (3a), take two of the independent exterior A-probe C vectors. Their distinct C directions are independent generically; imposing both evaluations gives a d-by-(z-2) quotient with beta scalar generic constraints. Thus their two L spaces each have dimension d(z-1)-beta, intersection dimension d(z-2)-beta, and sum dimension dz-beta=K. The nonnegative quotient dimensions and independent directions follow from (3a), since d>=1 and beta>=0. For (3b) take two non-owner C arms; after removing their independent A directions the same argument gives intersection dimension (d-2)z-beta and each dimension (d-1)z-beta. Again the sum fills W. Hence in either sector the exact generic codimension is
    S-K.                                                   (4)
This extends (1) across one independent-row relation without any assumption that the row L_i are unrelated generic subspaces. It does not resolve larger excesses; (2) precisely identifies the remaining correlated tensor-span problem.

For arbitrary y one can partition B into supported blocks of dimensions y_j, distribute p_j owners, gamma_j C arms (including those owners), and q_j A-only probes. Their respective sums are p,gamma,q. Every B arm is present in every block: owner B arms outside a block become ordinary B-only arms there. Thus beta is shared and the number of local owners is p_j. If each local block is full by (1), (4), or another proved mixed-rank theorem, the original mixed span is full. All local factors can be realized on one common supported parameter space, so the finitely many nonzero-minor open conditions have nonempty intersection. This is a sufficient allocation criterion for arbitrary widths and rounded budgets.

## 3. Complete pure two-arm generic rank (all parameters)

The pure problem p=gamma=0 has beta B arms and q A arms in (d,y,z). Its exact generic codimension P(d,y,z;beta,q) is
    z=1:                  [d-beta]_+ [y-q]_+;
    z>=2, beta>(z-1)d:    [dz-beta]_+ [y-q]_+;
    z>=2, q>(z-1)y:       [yz-q]_+ [d-beta]_+;
    otherwise:            [dyz-y beta-d q]_+.                (5)
Overlapping cases agree. This completes the pure two-arm formula at both imbalance extremes and every subabundant count, using the previously proved three-dimensional Euclidean-pole core.

Proof. z=1 is the matrix row/column quotient. If beta>(z-1)d, W in Section 1 has dimension K=[dz-beta]_+<d. A generic evaluation W->A* at a C vector is injective: for a witness, distribute the K surviving dimensions among z coordinate C-columns (each column's residual dimension <=d) with all surviving A* subspaces in direct sum, possible because K<d. In each column choose complementary right constraints, totaling beta if beta<=dz; if beta>dz fill everything and allow repetitions. Evaluation at a C vector all of whose coordinates are nonzero reads the direct sum, hence injective. This condition holds on a nonempty open of actual B-arm factors and the free C vector. The q A-probes therefore force their respective row pencils zero, killing min(y,q)*K generically. This gives the second case, and interchange A,B gives the third.

In the remaining balanced sector beta<=(z-1)d and q<=(z-1)y, if beta<=d and q<=y normalize the independent A directions of B arms and B directions of A arms. In the d-by-y matrix of C covectors, a marked row or column imposes one direction, two marks at a cell impose two independent directions since z>=2. Exact codimension is dyz-y beta-d q. Otherwise by interchanging A,B if needed assume d<=beta<=(z-1)d. Write beta=t d+k, 0<=k<d. We use the prior three-dimensional pure two-arm rank core (the Appendix of friedland_h3_general_width_PROOF.md, which rederives the pinned Euclidean-pole proof): for common factor of dimension 3, beta'=d+k, q'=y+m with 0<=k<=d, 0<=m<=y, exact residual dimension is
    [ (y-m)(d-k)-mk ]_+ = [3dy-y beta'-d q']_+.            (6)
The cited proof constructs high/low row and column factors and reduces to a compatibility matrix of shape mk by (y-m)(d-k), proves its rank is the minimum via recursive simple-pole pivots, then specializes at actual finite nonsingular factors. We rely on that symbolic rank statement, not an extrapolation from finite certificates.

For k=0, split the common C axis into t lines wholly filled by B arms (d each), and z-t lines wholly filled by A arms (y each). At q_*=y(z-t) A arms the dimension count is exact and full. At any q<=q_* select a subset of these A arms, whose d-dimensional contributions were independent modulo B arms; for q>=q_* pad.

For k>0, 1<=t<=z-2. Split common C into t-1 full-B lines, z-t-2 full-A lines and a single 3-dimensional core. Take q_floor=floor(y(dz-beta)/d) or q_ceil=ceil(y(dz-beta)/d). The remaining q' in the core is respectively floor(2y-ky/d) or ceil(2y-ky/d), each in [y,2y]. The core rank (6) proves subabundance (all expected directions independent) at q_floor and fullness at q_ceil. The block gluing holds because the fixed pair in each partial arm contains its supported C factor: the separate common-axis blocks receive disjoint arms. At all q<=q_floor drop some A arms, preserving independence, and at q>=q_ceil pad. These are all integer q. Generic rank cannot exceed the dimension count, and the constructed specializations attain it. This proves (5).

## 4. Arbitrary-width owner-row deletion and exact rank

Theorem. Suppose d>=2 and p=gamma (every C arm is an owner) and
    beta >= (d-1)(z-1)+1.                                  (7)
Then the exact generic codimension of the mixed problem is
    P(d,[y-p]_+,z;beta,q),                                 (8)
with value 0 if y<=p. Unlike arbitrary supported gluing, this is an equality for the original mixed problem, without a generic-independent-subspace assumption.

Indeed Section 1 gives O=0 for every owner, so its B-vector is mapped to the zero row of W. The generic p B-vectors span min(y,p) dimensions, leaving a map from a [y-p]_+-dimensional B quotient to W. All q exterior A probes project generically (their B factors were free from all owners), while W is defined by beta freely generic right pairs, including owner pairs. Thus the remaining rank problem is precisely pure two-arm with no ties. Section 3 gives (8).

More generally, if beta>=(d-1)z, even when gamma>p, both O and C0 of Section 1 vanish, so ALL gamma row constraints force entire corresponding W rows to be zero, not only one evaluation. Then the exact residual codimension is
    h K - min(h K, min(d,K) q),
    h=[y-gamma]_+, K=[dz-beta]_+.                          (9)
Indeed this is the pure formula (5) on the quotient of B. It also has a direct proof not using the old 3-core: K<=z. Specialize right constraint pairs so that exactly K C coordinate columns each leave a one-dimensional A* line, other columns zero. Choose these K lines full-spark (every subset of at most d independent). For beta>dz nothing remains. To attain max rank q min(d,K) truncated by hK, assign each of q probes a subset of at most min(d,K) distinct surviving columns and give its C vector support on that subset. Since the corresponding A directions are independent, the probe produces that many independent scalar B-row evaluations. Choose B vectors full-spark across probes. If q<=h, select min(d,K) columns per probe so no column is used more than h times (automatic). If q>=h and q min(d,K)<=hK, distribute this many incidences cyclically through K columns in groups of min(d,K), so each column receives at most h. If q min(d,K)>=hK, distribute hK incidences cyclically through K columns in q groups of size at most min(d,K), each column used exactly h. In all cases read exactly min(hK,q min(d,K)) independent scalars. The construction proves a nonempty rank open for the reduced pure problem, which intersects all row-elimination opens. This is arbitrary width, arbitrary owner count, and any rounded budget.

Remark. The exact-budget obstruction in the previous paper beta>(d-1)z now has a quantitative rank explanation. Large beta kills whole owner rows; some nominal expected owner outputs were redundant. The boundary (7) is particularly useful when the zero owner rows cost NO expected dimensions.

## 5. Unbounded three-parameter perfect H3 family

For any d>=2,z>=4,y>=2 with d dividing (y-1)(z+d-2), let
    K=z+d-2,
    beta=(d-1)(z-1)+1,
    alpha=1+(y-1)K/d.
The local one-owner problem (d,y,z;p=gamma=1,beta,q=alpha-1) is full at exact budget. By (7) delete its owner row; the pure problem (d,y-1,z) has K=dz-beta and q=(y-1)K/d. Here d<=beta<=(z-1)d (since z>=4,d>=2) and K>=d, so (5) gives zero codimension. This applies to ANY such d,y,z, not just a few dimensions.

Let original dimensions be
    a=z, b=d alpha=d+(y-1)(z+d-2), c=y beta.
Then c-b=(z-2)(y(d-2)+1)>0, b>=a>=4, and
    (a-1)(b-1)-c=(y-1)(z-1)^2-y>0.
Hence strict H3 holds. The arithmetic is
    a+b+c-2=d y z,
    abc/(a+b+c-2)=alpha beta,
an integer. Divide the original b-axis into alpha blocks of dimension d, the c-axis into beta blocks of dimension y, and leave the a-axis of dimension z undivided. Put one full owner in each of the alpha beta cells. A fixed cell receives one full owner, alpha-1 A-only arms from its A fiber, beta-1 B-only arms from its B fiber, and no additional C arms. The distinct source sets provide independently realizable local factors on each cell. Each cell's nonzero full minor lifts to a nonzero polynomial on the shared supported parameter space, so all cells full simultaneously by the finite-open product argument. This is an actual onto original tangent map at the exact required rank. Thus a three-parameter infinite sector is proved: in particular y=1+d t for any integer t>=1, with arbitrary d>=2,z>=4. No bound on either the width or the local dimensions. We do not assert that other previous constructions fail on this sector.

Example illustrating nonuniformity with existing gates: d=5,z=7,t=1 gives y=6,alpha=11,beta=25, original (7,55,150), n=275. The mixed local dimension 5*6*7=210 is much smaller than the original 57750. For every admissible triple the proof is symbolic; examples do not establish the sector.

As in earlier research, an onto actual complex Jacobian has a nonzero abc-row maximal minor of total degree at most 2abc. The Cartesian grid {0,...,2abc} in every factor coordinate contains a nonzero evaluation of this polynomial (successive univariate root bounds). This full bounded witness is fixed before any target tensor, so the exact official linear-existence formulation follows for the proved family.

## 6. Scope and verification

check.py uses literal mixed tangent rows, modular Gaussian elimination over primes 1009 and 1013, and tests the formulas against actual generic factor trials. The first trial can have accidental rank drop; a second fixed-prime trial is allowed, and both must never exceed the proved generic rank. All parameter tests use seeded exact modular arithmetic. The arithmetic family checks and four literal local cores are controls, not substitutes for the proofs. verification.log records the outcomes.

New contributions in this manuscript are (1)-(4) for arbitrary widths, completion (5) of the pure two-arm codimension formula using the retained earlier 3-core, the exact deletion regimes (8)-(9), and their three-parameter perfect-grid application. The dependent 3-core proof was read, not independently kernel-checked during this turn. General excess N-y in (2) with correlated L_i is still open; we have not established an all-format grid or supported allocation for arbitrary perfect/rounded H3. No claim that H3 is entirely solved.

References:
* S. Friedland, On the generic and typical ranks of 3-tensors, https://arxiv.org/abs/0805.3777.
* H. Abo, G. Ottaviani, C. Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191.
* Exact official H3: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 .
* Prior archived friedland_h3_general_width_PROOF.md (2026-12-13), Appendix: 3D pure two-arm core and Euclidean-pole induction (pinned source in that file); immediate prior exact pencil nested manuscript; earlier quiver primitive rank manuscript. No full history/priority audit.

## 7. Positive owner-row residual: exact deformation gate

A further proof treats p=gamma=1 with owner-row residual strictly positive, outside (7). Assume d>=2,z>=2,y=h+1 with h>=1. Put
    O=(d-1)(z-1)-beta+1=(d-1)u,  u a positive integer,
    K=dz-beta=O+d+z-2,
    q=(hK+O)/d,
and suppose beta>=1, q is integral, and
    h*(K mod d) <= u <= h*(z-2-u).                         (10)
Then the actual mixed problem is full at this exact q. Unlike Section 4, the owner row does NOT vanish initially. It is killed and its redundant probe outputs transferred to the other rows using a deformation of actual factor vectors.

Normalize the full owner's B factor to e_0. The dual consists of one owner row of dimension O and h other rows of dimension K. Place u additional A-probes on the owner row (B factor e_0); their C factors are generic. After imposing them, the owner row descends to a (d-1)-by-(z-1-u) quotient with beta-1 independent generic scalar constraints. Since beta-1=(d-1)(z-1-u), its dimension is zero. Their rank is exactly (d-1)u (each of the u probes has one missing output, its evaluation along the owner's A factor a_0).

Distribute the remaining q-u=(hK-u)/d probes among the h unowned rows, with q_i on row i, satisfying
    u+1 <= q_i <= floor(K/d).
These are integer intervals. The lower sum condition follows from u<=h(K-d(u+1))=h(z-2-u), and the upper sum condition from u>=h(K mod d); q-u is integral. Thus such an allocation exists. Each unowned row after its q_i probes has residual dimension K-d q_i, exactly, by the quotient C/span(its q_i probe vectors) and independent generic scalar right-arm conditions. Their total dimension is u. Each residual row has *injective evaluation at a_0*: imposing F_i(a_0,-)=0 additionally leaves a (d-1)-by-(z-q_i) quotient with beta-1 generic scalar tests (the one corresponding to a_0 is redundant). Because q_i>=u+1, we have (d-1)(z-q_i)<=beta-1, so the row becomes zero. All these assertions hold on simultaneous nonempty rank opens of the common actual factor space.

Assign the u owner-row probes to donors, exactly K-d q_i to row i. For a given donor i its evaluation at a_0 is injective, hence varying a probe C vector c'_j yields a spanning space of scalar tests F_i(a_0,c'_j) on the donor residual. The assigned probe C vectors are freely variable, independent of the donor's own probe factors. They generically give independent tests on that donor. Their minors and the owner-row independence conditions meet on the common irreducible factor space. Now move each assigned owner-row probe B factor from e_0 to e_0+epsilon e_i, leaving its C vector unchanged. This is an actual mixed tangent family. On the base residual, the missing output along a_0 is exactly epsilon F_i(a_0,c'_j). These u tests are independent on the direct sum of donor residuals. In the base probe map, take a maximal pivot block and eliminate it in the deformed map. The first-order Schur complement is the induced kernel-to-cokernel map of these actual variations, which has rank u. Therefore a full maximal minor is a nonzero rational function/polynomial in epsilon, and a finite nonzero epsilon makes the original mixed span full. This proves (10), not merely a dimension count.

There is an optional exact extension by peeling: if some 0<h0<=h satisfies (10) with h0 in place of h, and d divides (h-h0)K, first peel h-h0 unowned B rows as a pure two-arm block with (h-h0)K/d A-probes. The pure theorem (5) makes that block full (here beta>=d and beta<=(z-1)d suffice). The retained block has integral q0=(h0 K+O)/d and the deformation above applies. Common-factor open gluing is as before. This is a sufficient gate, not a necessary criterion.

## 8. Second three-parameter perfect family with positive O

For every d>=2,s>=1,h>=s, set
    z=d(s+1)+2, y=h+1, beta=d^2,
    u=d s, O=(d-1)d s, K=d(ds+2),
    q=h(ds+2)+(d-1)s, alpha=q+1.
All integers are positive. Conditions (10) hold: K mod d=0, z-2-u=d, so u<=h d. Explicitly put ds+1 probes on s donor rows, ds+2 on the other h-s rows, and ds probes on the owner row; the ds owner missing outputs fill exactly d residual dimensions on each of the s donors. The local one-owner space is full at exact budget by Section 7.

The sorted original H3 dimensions are
    a=z, b=y d^2, c=d alpha.
Indeed a>=4, b>a since h>=s, and c-b=d[1+h(d(s-1)+2)+(d-1)s-d]>0 (its minimum for s>=1 is 2dh). Furthermore
    a+b+c-2=d y z,
    (a-1)(b-1)-c=z y(d^2-d)-1>0,
    abc/(a+b+c-2)=alpha beta.
Therefore H3 is in its strict rectangular range at a perfect budget. Split the original c-axis into alpha d-dimensional subspaces, b-axis into beta y-dimensional subspaces, and leave a-axis unchanged. Use one owner per cell and the proven mixed deformation gate. The same product-of-minors gluing as Section 5 gives an actual bounded witness at the exact n=alpha beta, for all parameters in this sector. This is distinct from the owner-deletion boundary of Section 5, since O>0. No archive-wide novelty claim.

deform_check.py validates the exact count, inequalities, and several literal final-rank local witnesses for this gate and family. It is a control of the symbolic proof, not the proof itself.
