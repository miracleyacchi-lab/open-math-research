# F-037-global — A degree-sequence obstruction to first-order grids, and two infinite exact-rank families beyond it

2026-12-02 JST. **M (mathematical obstruction and uniform induction) + C (literal exact finite witnesses), Lean P, original Friedland conjecture O.** The earlier F035/F036 global perturbation records are the starting point. No claim of literature novelty. This record does not assert the entire conjecture is proved.

## A. A rigorous obstruction to the F035 first-order criterion

Use a coordinate support S of r distinct cells of an a by b grid. Let d_i and e_j be the occupied row and column degrees. Choose third vectors z_t. At the zero-order grid, a dual covector H_ij on a missing cell annihilates the occupied labels incident to its row or column. Its residual dimension is at least max(0,c-d_i-e_j), with equality for general-position third vectors. The F035 first-order equations are the ordered pairs t,s of occupied cells sharing a row or column. A row-sharing pair gives the equation at z_t in the missing cells of the target column j, with coefficients p_t[l]-p_s[l]; a column-sharing pair gives its transpose. This is the specified sufficient first-order system, not every possible higher-order deformation of the original Jacobian.

Restrict residual covectors to be supported in an arbitrary set J of columns. Their dimension D_J is at least

    sum_(j in J) ((a-e_j)(c-e_j)-r+sum_(i occupied in j) d_i).

Only P_J=sum_(j in J) sum_(i occupied in j)(d_i-1) row-sharing equations, and at most Q=sum_j e_j(e_j-1) column-sharing equations can act. Hence the kernel of the F035 system has dimension at least

    sum_(j in J) ((a-e_j)(c-e_j-1)-(r-a)) - Q.

Maximizing over J gives the stronger necessary condition and bound

    dim ker >= max(0, sum_j G(e_j)),
    G(e)=max(0,(a-e)(c-e-1)-(r-a))-e(e-1)
        =max(ac-r-(a+c-2)e, -e(e-1)).

This holds for **every support and every choice of coefficients in the stated system** (also without general-position third vectors, since the residual dimension bound remains valid). It does not disprove generic rank, nor exclude other perturbation constraints or higher-order effects.

### A discrete convexity argument removes the support restriction

Assume 3<=a<=c and c<=r<=2c-a. Put F(e)=(a-e)(c-e-1)-(r-a). F is nonincreasing on the integer interval [0,a-1], F(a-2)=2c-r-a+2>=2, F(a-1)=c-r<=0, F(a)=a-r<=0. Thus G(e) is affine for e=0,...,a-2, and G(a-1)=-(a-1)(a-2), G(a)=-a(a-1). The penultimate difference is at least the earlier affine difference because G is the maximum of the affine and quadratic expressions. It is at most the final difference -(2a-2), since G(a-2)-(2G(a-1)-G(a))=2c-r-a>=0. Therefore G is discretely convex on [0,a]. For any column degrees with sum r, the sum of G is minimized by degrees floor(r/b), ceil(r/b); this follows by replacing two values differing by >=2 by two values one unit closer. Consequently:

- (a,b,c,r)=(5,15,35,50): at minimum ten columns have e=3, five e=4; G(3)=11,G(4)=-12. The F035 first-order criterion has kernel dimension >=50 for every coordinate support in the orientation (5,15;35).
- (6,18,49,75): at minimum fifteen columns have e=4, three e=5; G(4)=7,G(5)=-20. Kernel dimension >=45 for every support in the orientation (6,18;49).

These are strictly stronger than a finite failed random search. For the infinite family (5,3t,6t+5), r=10t, t>=3, the same calculation gives kernel >=4t^2-10t; at c=6t+6 it gives >=4t^2-6t for t>=2. For (6,18+66k,49+150k), r=75+275k, k>=0, it gives >=(3+11k)(15+125k); at c=50+150k it gives >=(3+11k)(25+125k). These are obstructions to the old first-order system, not the conjecture.

### Per-label graph and flow bounds

For a fixed occupied label t=(u,v), the scalar unknowns H_ij(z_t) outside row u and column v are attached to missing edges in the remaining bipartite graph. An equation vertex (row or column) is available precisely when the relevant cross cell (i,v) or (u,j) is occupied. For this fixed label the coefficient entries are freely specializable independently, by fixing p_t=q_t=0 and assigning the distinct p_s and q_s entries for the other equation vertices. Generic rank is thus maximum matching size between missing edges and available endpoints (determinant expansion in independent entries); the same maximal rank for every t is possible simultaneously by a nonzero product of minor polynomials. In a connected component with E edges and P available vertices, rank=min(E,P): if a vertex is unavailable, root a spanning tree there and assign each available vertex its distinct parent edge; if all vertices are available, a tree gives E independent edges, and in a cyclic component a spanning unicyclic graph admits an orientation assigning distinct edges to all vertices. Isolated vertices satisfy the same formula.

For a general residual system, construct a flow network source -> missing cell (capacity w_ij=max(0,c-d_i-e_j), in general position) -> (cell,label) (capacity 1) -> its available equation vertices at that label (capacity 1) -> sink (capacity 1 per equation). The maximum flow bounds the rank above: factor the system through scalar evaluations (cell,label) and expand any nonzero minor by Cauchy-Binet. Selected evaluations for any cell cannot exceed its w_ij independent coordinates, and one evaluation cannot serve two selected independent rows in a nonzero determinant term. Thus a flow of size equal to the rank exists. It is only an upper bound; equality or sufficiency for every support is not proved. Exact previous-orientation examples gave bounds 475/545 on the consecutive balanced support and 495/545 on a switched support for (5,15,35); 1026/1071 for both sampled supports of (6,18,49). The earlier observed ranks attained these numerical bounds. The degree-sequence proof above is independent of these samples.

## B. Exact width-extension lemma (all subsequent widths, not repeated finite tests)

Let V=C^a, W=C^b, Z=C^n. In a marked local tangent problem use r points, m of which have nonzero third factors z_s. The marked middle factors are y_s=f_s, s=1,...,m, so m<=b. All remaining r-m points have third factor zero, called dummies. For a dual tensor, write H_j in (V tensor Z)^* for its middle coordinate j. The marked tangent conditions imply H_j(x_s,z_s)=0 for every j,s. Define U as the space of forms with those conditions, and N_s={H in U:H(x_s,-)=H(-,z_s)=0}. Then the entire marked-only annihilator is exactly

    N_1 direct sum ... direct sum N_m direct sum U^(b-m).

Each dummy (x_l,y_l,0) adds exactly the vector equation sum_j y_l[j] H_j(x_l,-)=0 in Z^*. This description follows directly by differentiating x tensor y tensor z in its three factors.

Suppose a base (a,b0,n;r0,m) has full original tangent rank with fixed marked pairs (x_s,z_s), and a collection of q dummy products on p new middle coordinates yields an injective evaluation map U^p -> (Z^*)^q. Then **for every integer l>=0** the local problem (a,b0+p*l,n;r0+q*l,m) has a full tangent witness. Indeed, zero-pad all old middle factors, retain exactly the same marked pairs, and append the q dummy products with middle factors supported on the new p coordinates and zero third factors. A dual annihilator restricts to zero on the old coordinates by the base witness; its new coordinates lie in U^p and vanish by the increment witness. Repeat. This is also valid over a finite field, so the literal finite-field bases and increment matrices below produce actual local witnesses at every subsequent width. Lifting any full-rank integer matrix from a finite field to Q/C preserves full rank. No new seed is required at larger widths.

### Exact base + increment witnesses

`friedland_f037_extension.py --full` actually ran with GF(1009). All three parameter tuples succeeded on attempt 1. The same marked factors are used for each base and its increment. The script independently checks the full original Jacobian and the direct growth equations, in addition to the reduced matrices. For the growth matrices the m sample constraints per new middle coordinate are included explicitly; the matrix sizes are square.

| a | n | m | b0 | r0 | increment (p,q) | reduced base rank | reduced increment rank | full base rank | direct growth rank |
|---:|---:|---:|---:|---:|---|---|---|---|---|
| 5 | 6 | 20 | 30 | 40 | (6,10) | 120/120 | 60/60 | 900/900 (900x1640) | 180/180 |
| 5 | 9 | 30 | 36 | 50 | (6,10) | 180/180 | 90/90 | 1620/1620 (1620x2500) | 270/270 |
| 6 | 6 | 25 | 50 | 75 | (6,11) | 300/300 | 66/66 | 1800/1800 (1800x4650) | 216/216 |

Literal coordinates in `F037_extension_certificates_GF1009.json`. Same literal coefficients (not a new random search) also passed all six reduced base/growth ranks over GF(1013), as recorded in `F037_small_and_independent.log`. GF(1009) direct full-base checks alone are sufficient for the base proof; independent direct growth checks are sufficient for its induction.

## C. Actual global rank-sharp conclusions, not just more local conditions

For an original a x b x c tensor, partition the middle axis into blocks of widths n_i. Choose r point labels and disjoint marked groups of sizes m_i summing to r. In block i require the marked problem (a,c,n_i;r,m_i) from B. Its factors x,y are shared across all blocks, but the third vector restricted to a block is zero for points not marked in that block. Each block's full-rank witness proves that its full-rank minor polynomial is not identically zero in these shared and block-specific variables. The product of the finitely many nonzero minor polynomials is nonzero over C, so there is a simultaneous choice. For the common factors, each point's x/y derivative is supported only in its own block, and derivatives in the partitioned direction may vary independently in every block. Hence the actual original tangent image contains the direct sum of the full block spaces, i.e. the entire original tensor space. This is a global proof, not an assumption that arbitrary separately chosen factors agree.

### Family A: every integer t>=2

    grank_C(5,3t,6t+6)=10t.

For t>=4 even, partition the axis 3t into t/2 blocks of width 6, assign 20 marks per block (total 10t), use the first base plus t-4 increments to get local middle width 6t+6 and r=10t. For odd t>=5 use one width-9 block with 30 marks and (t-3)/2 width-6 blocks with 20 each; use the second base plus t-5 increments on the width-9 block, first base plus t-4 on the others. Sum widths =3t, sum marks=10t. Thus the common-factor gluing proves the full original Jacobian rank. The two bounded exceptions t=2,3 have literal direct whole-tensor GF(1009) witnesses (5,6,18;r20) rank540/540 and (5,9,24;r30) rank1080/1080, recorded in `F037_small_certificates_GF1009.json` and `F037_small_and_independent.log`.

At c=6t+6, the dimension-count denominator is 9(t+1), and abc=90t(t+1), so the lower bound is 10t. The ordered critical constraint c<=(5-1)(3t-1) holds for t>=2, with b>=5. All t>=2 are covered by the proof, not by extrapolation from tests.

### Family B: every integer k>=0

    grank_C(6,18+66k,50+150k)=75+275k.

Use 3+11k blocks of width 6 in the axis 18+66k, with 25 marks each. Third base plus 25k increments gives middle width 50+150k and r=75+275k. Sum marks is exactly r. Apply the same global gluing. The denominator is 72+216k=72(1+3k); r=(25/6)b and c=50(1+3k), giving r(a+b+c-2)=abc. The ordered critical upper bound is satisfied (c<=5(b-1)).

### Projection to the whole equal-rank terminal plateau

At a perfect endpoint c0 with r(a+b+c0-2)=ab*c0, set d=ab-r, D0=a+b+c0-2. For c=c0-delta (nonnegative integer delta<c0), the expected rank equals r iff (d+1)delta<D0. Project the existing full tangent witness along the third original factor to obtain an upper bound r, and the expected lower bound gives equality. In particular for Family A, 0<=delta<=floor((9t+8)/(5t+1)); for Family B, 0<=delta<=floor((71+216k)/(34+121k)). Retain the ordered dimension hypotheses when using the Friedland formulation. Thus (5,15,35) has exact generic rank 50, and (6,18,49) has exact generic rank 75, despite the all-support obstruction to the previous criterion in those orientations. This conclusion is a finite-base/uniform-growth mathematical proof, not a new Lean certification.

## D. Reproduction and limits

Run `python friedland_f037_extension.py --full`, then `python friedland_f037_small_and_independent.py` (NumPy and Numba). The logs and literal coordinates are attached. The mathematical proof of the increments/gluing and exact finite witnesses establishes the claimed infinite families; it does not prove all rational ratios or every format. The base/extension construction is applicable to other parameter rays if exact seeds of the required types can be proved, but no universal seed-existence result is claimed. The all-support degree bound concerns the specified F035 first-order equation system only, and does not exclude alternative orientations or more general perturbations. No Lean/lake execution or official submission was performed. The original conjecture remains open in the FormalConjectures statement `isGenericRank_of_le_critical`; see https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ and Friedland arXiv:0805.3777.
