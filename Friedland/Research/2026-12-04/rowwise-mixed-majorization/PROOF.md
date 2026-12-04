# Rowwise mixed-token majorization: arbitrary group weights and an unbounded odd-budget family

2026-12-04 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical. Mathematical result (M); exact finite computation (C); no new Lean kernel acceptance, original conjecture remains open. Extends global-grid-token-transport (blob 174231f0a341a6e863baf968e36642ee3bc2f51f) and mixed-terminal-rational-transport (34763a697f98d0cdf37236caa1f293da850a1335). Starting ledger b28843e10a4025ba223c00d09a4a676adce44d87, refreshed 4c7cb3953935991f8fc72796fefd356279c964d8; original source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read RESEARCH_WORKFLOW, VERIFICATION, prior arbitrary-grid and parity proofs, and reviewed prior ledger/automated research. This is not a claim of priority over the literature.

## 1. A rowwise global rank theorem

Take a marked grid of r distinct cells in [a] x [b]. Row support R_p and size d_p; column support C_q and size e_q. Label each mark i=(p,q). Choose a total order of the marks within each row and each column. For each row token (an earlier mark paired with every later mark in that row), choose a destination row h whose support is disjoint from the entire origin row support. Pure row token: for each pair i,j, impose the two transported evaluations at holes (h,col(i)) against z_j and (h,col(j)) against z_i. All these label sets at a given hole are distinct, and disjoint from the base labels in its row and column. Let S_pq be the union of base and pure-row routed labels at a hole (p,q), and B_pq=[c-|S_pq|]_+.

A column token t=(q,j) consists of all pairs of the mark at position j with later marks in column q. Use an unrestricted common direction v_t in C^b. At row p in its suffix, the group consists of w_pt distinct partner labels: at its pivot, w_pt=e_q-j (positions numbered 1..e_q); at each later endpoint w_pt=1. For fixed p all these evaluating labels, across all column tokens, are distinct (one per other mark in each column through p); none occurs in ANY S_pq of that row. Indeed their columns are in R_p and their rows differ from p; base labels are in row p or hole column q outside R_p, and any incoming pure row token comes from a row whose entire column support avoids R_p.

Sort the nonzero group weights w_pt descending (pad with zeros), and sort the hole capacities B_pq descending, also pad with zeros. Write W_p=sum_t w_pt, D_p=sum_q B_pq, W_pk and B_pk for the first k sums. Set delta_p=max_{k>=0}(W_pk-B_pk), including k=0 and padding until both lists are exhausted. Then the actual generic r-term tensor differential has corank at most
    sum_p (D_p-W_p+delta_p).
In particular, if W_p=D_p and W_pk<=B_pk for every p,k, the full differential is surjective. No global disjoint destination clusters, token size bound, or integer partition of whole tokens into columns is required. For this sufficient criterion we do require the indicated disjoint-origin row routes; it is not a necessity for the original differential.

## 2. Proof, including shared-parameter compatibility

Use x_i=e_p+eps*u_i(tau), y_i=f_q+eps*v_i(eta) and common z_i. Within a row put u_i=tau^j e_h for its pure token, last mark zero; within a column put v_i=eta^j v_t for the mixed token, last mark zero. For nonzero parameters a dual tensor H annihilating the actual differential satisfies H(x_i,y_i,-)=0, F_i(x_i,-)=F_i(-,y_i)=0, where F_i=H(-,-,z_i). For i,j sharing a row, use the third-arm equation H(x_j,y_j,-)=0, hence F_i(x_j,y_j)=0, and first-arm/second-arm equation F_i(x_i,y_j)=0. Subtract and divide by eps. For a shared column use H(x_j,y_j,-)=0 and F_i(x_j,y_i)=0, subtract and divide by eps. Then divide by the leading power tau^j or eta^j according to the earlier mark, including both directed versions. Iterated limits eps->0, tau->0, eta->0 give marked cells identically zero, the base evaluation constraints, the pure row token evaluations, and for each mixed column group at row p equations H(e_p,v_t,z_i)=0 for the partner labels i. The signs do not affect rank. Every finite-parameter equation is a consequence of actual differential annihilation. Nonzero minors at the iterated limit lift to some nonzero parameters.

Take full-spark z (generic, every <=c vectors independent). Base/pure constraints leave K_pq, a space of linear forms on C^c, dimension B_pq. Fix p. Crucially, none of the distinct evaluating labels of the column groups at p occurs in its base/pure constraints. After fixing those constraints, the group evaluation vectors are independently free parameters for this row. For token t, its available equation subspace of (direct sum_q K_pq)^* is
    L_t={ (v_t[q] z restricted to K_pq)_q : z in C^c }.
For a subset T of k groups, specialize their directions to distinct coordinate columns of the k largest capacities, or to all positive-capacity columns if fewer. The sum of their equation subspaces then has dimension >=B_pk. Therefore the same lower bound holds simultaneously for every T on a nonempty open set of directions: each required rank minor is a nonzero polynomial in the common directions (K fixed), and finite products are nonzero.

For arbitrary subspaces L_t and w_t freely chosen vectors from each, the independent representative criterion is that for every subset of groups the dimension of its sum is at least the total requested count. Proof: repeat each subspace w_t times. For a list of subspaces with dim of each subset sum >= subset size, induction selects a tight nonempty proper subset, chooses independent representatives there, and applies induction in the quotient to the complement. If there is no proper nonempty tight subset, choose a nonzero vector in one subspace and quotient its line; every subset of remaining subspaces loses at most one dimension, hence satisfies the inequalities. The one-element case is immediate. This proves the criterion for repeated subspaces too. Adding a common auxiliary space of dimension delta_p to every L_t gives the criterion, because every nonempty T of size k has dim(sum L_t)+delta_p >= B_pk+delta_p >= sum_{t in T} w_t. Project independent representatives back: their rank is at least W_p-delta_p. They can be realized by the independently free evaluation vectors of the corresponding labels. Thus some reduced row minor attains this rank, while all base/pure constraints at that row retain their full-spark rank. Requiring global full spark causes no problem (open sets intersect). This argument gives a nonzero minor of the unreduced limiting row system, in the original common z and direction parameters.

Do NOT select directions or evaluation vectors independently for all rows at once. Instead the nonzero row minor polynomials for each row are all on the SAME parameter space. Their product is nonzero, so one common choice realizes all row ranks simultaneously. The limiting system is a direct sum over rows. Its rank bound lifts as above to the true Jacobian. At the expected ceiling r, full rank implies dominance of the r-term sum polynomial map, hence a nonempty open subset of actual rank <=r. The parameter count gives equality. This proof does not assume generic independent abstract tangent spaces.

## 3. An arithmetic sufficient condition using edge coloring

Let a even, 1<=d<=b/2, r=ad, c(b-d)=d(a+b-2) (perfect format). Define E=ceil(ad/b), F=b-2d, P=c-2d-E+1, U=c-d-E, L=max(0,E-1-P), K=ceil(d/E).
If P>=1, U>=E-1, and
    K*L*(L+1)/2 <= F*(d-1),
then grank_C(a,b,c)=ad.

Construct row p by the d consecutive cyclic columns pd,...,pd+d-1 mod b. Consecutive pairs of rows (0,1),(2,3),... have disjoint support. Every column degree is floor(ad/b) or E. Send all pure row tokens of each row to its partner. At a hole (p,q), the base/pure count is d+e_q+(d-1)*1_{q in partner support}; this is <=c under the hypotheses. Thus the d partner holes have B>=P and the F other holes have B>=U=P+d-1. Also
    D_p=(b-d)(c-d)-r+sum_{q in R_p}e_q-d(d-1)
       =sum_{q in R_p}(e_q-1)=W_p
by the perfect relation.

Split each row vertex of the marked bipartite graph into K vertices of degree <=E. The resulting bipartite graph has maximum degree E, so it has a proper E-edge coloring: pad the two sides to equal size, fill deficits using parallel edges to make it E-regular, then repeatedly apply Hall's perfect matching theorem (degree count proves Hall) and delete a perfect matching. Order each column by increasing color 1..E. For a pivot of color k its group weight is at most E-k; each row has at most K edges of each color. Nonpivot groups have weight 1 and P>=1. Therefore
    sum_t [w_pt-P]_+ <= K*(1+...+L) <= F*(d-1).
For k<=F, each weight <=U and the largest k hole capacities sum to at least kU. For F<=k<=b-d, the weights sum to at most kP+F(d-1), while the largest k capacities sum to at least kP+F(d-1). For k>=b-d use W_p=D_p. Thus rowwise majorization holds; section 1 proves the claim. There is no restriction on the column degree E or on divisibility of r by b.

## 4. Application: an unbounded odd-budget perfect family

For every integer t>=1 choose
    a=36t+6, b=28t, c=48t+3, d=12t, r=ad.
Then r(a+b+c-2)=abc, and the sorted axes (b,a,c) are critical. Here F=4t, E=ceil((108t+18)/7), K=1, P=24t+4-E, U=36t+3-E. Since E<=16t+3 and E>=12t, P>=8t+1, U>=20t>=E-1, L<=8t+1. For t>=2,
    L(L+1)/2 <= 32t^2+12t+1 <= 48t^2-4t=F(d-1).
For t=1 the values E=18,P=10,L=7 give 28<=44. Therefore
    grank_C(28t,36t+6,48t+3)=432t^2+72t
for all t>=1, by a uniform proof with no finite computational bases.

In the old column-pure routing orientation, X(e)=e(e-1)+ac-r-e(a+c-2) is the exact per-column required directed count at a perfect grid with no over-allocation. Since a even,c odd,r even, X(e) is odd for odd e. If t is not 1 mod 7, r/b is nonintegral and the balanced column grid contains both adjacent degrees, one odd. Pure column tokens each have even directed weight and cannot meet every demand. The mixed rowwise theorem bypasses this particular obstruction with unbounded degree. It does not prove that no different orientation or prior construction could establish these formats.

## 5. Audit and limits

Executed exact finite-field tests: NumPy/Numba modular elimination, SciPy matching with explicit edge checks, common token directions, Vandermonde evaluations at distinct nodes. For each hole use the polynomial basis product(x-x_i) times x^k for 0<=k<B_pq, with the product over distinct imposed labels. Check every row's majorization, no-overallocation, label disjointness and rank of both the reduced matrix and its transpose. Over GF(1009) and GF(1013), all rows for formats (4,4,6), (6,6,10), (8,9,12), (10,10,12), (10,22,25), (16,14,21), (18,28,33), and (42,28,51) passed: 114 rows per prime (228 row matrices plus their transposes); the last format has r=504, 42 row matrices, total dimension 8568. Six selected rows each over GF(10007) and GF(10009) for (78,56,99),r=1872, passed (total dimension 4672 per prime). Six literal original Jacobians for the first three formats (both primes), ranks 96,360,864 respectively, all full. Family arithmetic t=1..10000 checked. Exact code and output in conversation artifact; no computation on every huge format claimed. All tests completed without rank failures. Earlier attempt to launch streaming container was unsupported; subsequent non-streaming run completed. No Lean/lake in local environment; no new formal acceptance, no official submission changes.

Remaining: arbitrary r not divisible by any axis, nonperfect slack, orientations with no disjoint row routes, and an unconditional existence theorem for the rowwise majorization criterion or another global method. The mixed direction lemma is a sufficient criterion and the general original conjecture remains open.

References: Friedland https://arxiv.org/abs/0805.3777 ; Abo–Ottaviani–Peterson https://doi.org/10.1090/S0002-9947-08-04725-9 ; Bruzda–Friedland–Życzkowski https://doi.org/10.1080/03081087.2023.2211717 ; formal target https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical .
