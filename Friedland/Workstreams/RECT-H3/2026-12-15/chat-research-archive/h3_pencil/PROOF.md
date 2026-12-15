# RECT-H3: exact pencil ranks, nested grid allocation, and general projection obstructions

2026-12-15 JST. Research continuation of friedland_h3_grid_paired_20261215.zip (local manuscript read), friedland_h3_quiver_primitive_20261215.zip and friedland_h3_weighted_flow_20261215.zip. Official target: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 . This is a partial research result, NOT an unrestricted proof of H3. No novelty claim against the complete historical archive. No Lean verification or submission.

## 1. Mixed tangent notation

Over C, let dims (A,B,C)=(d,y,z). A full owner at (a,b,c) contributes A x b x c + a x B x c + a x b x C (tensor products throughout). Let p full owners, and q independent additional A-only arms, beta-p additional B-only arms, gamma-p additional C-only arms, so beta,gamma count B/C arms INCLUDING owners. All parameters freely generic except the three arms of each owner share its factors. Write alpha=p+q, the total A-arm count. Counts are nonnegative with p<=min(beta,gamma). Expected dimension is
    d alpha + y beta + z gamma - 2p.
We compute the actual generic codimension for ALL d=2,y,z,p,beta,gamma,q, not merely the case of one owner or the expected full-rank boundary.

## 2. Exact pencil rank theorem

Theorem 1 (unsaturated case). Suppose beta<=z and gamma<=y. Put
    x=y-gamma, w=z-beta,
    U=xw, L=gamma*w+beta*x, H=2U+L,
    M=max({0} union {x+w if p>0} union {x if beta>p} union {w if gamma>p}),
    D=U+min(floor(L/2),L-M).
Omit the conditional terms from M when their conditions are false. Then the exact generic codimension is
    H-min(H,2q,q+D).
Fullness holds iff q>=U+max(ceil(L/2),M).

Proof. A dual tensor is a y-by-z matrix of covectors on the two-dimensional A, or a homogeneous matrix pencil F(a). Normalize the beta independent C directions of B arms to beta marked column basis vectors, and the gamma independent B directions of C arms to gamma marked row basis vectors. In A, all beta+gamma-p directions are generic and pairwise nonproportional, except that the B and C arms of the same full owner share the same direction. Index the p shared directions by matched row-column pairs. Each B arm forces its entire column to vanish at its A direction, and each C arm forces its entire row to vanish at its A direction.

A cell marked in both row and column has two distinct directions forced to vanish, so is zero, except for the p matched owner cells. These have a one-dimensional pencil line but the full owner's A arm kills each completely. Thus after the beta B arms, gamma C arms and p owner A arms the residual matrix has:
* U wholly unmarked cells of dimension 2;
* L cells marked in precisely one axis, of dimension 1;
* all other cells zero.
The one-dimensional cell lines have directions indexed by their marked row or column. The p shared owner directions occur x+w times each; each unshared marked column direction occurs x times; each unshared marked row direction occurs w times. M is the maximum multiplicity (0 if there are no such cells). This description is exact for generic factors.

An exterior A-arm with a rank-one pair (b',c') reads the two coordinates of F(b',c') in A*. Hence the new rank is at most min(H,2q). Fix a nonzero A vector annihilated by a pencil-line direction of multiplicity M (if M=0 use any generic A vector). Evaluation at that vector has rank at most H-(U+M)=U+L-M on the residual pencil space. Among the 2q output coordinates choose q scalar evaluations at that fixed vector; the other q outputs contribute at most q. Thus new rank <=q+U+L-M. Including the bound q+U+floor(L/2) is harmless, since min(H,2q)<=q+floor(H/2) for integer q. This proves the stated upper bound.

For the matching lower bound, first evaluate each wholly unmarked coordinate cell (one genuine A arm per cell), killing 2 dimensions each. The residual line cells have two types: marked row / unmarked column (row stripes, each indexed by the unmarked column) and unmarked row / marked column (column stripes, each indexed by the unmarked row). We show that exactly min(floor(L/2),L-M) independent double-output probes can kill pairs of line cells; any remaining cell needs one probe. All probes use actual rank-one pairs, not arbitrary linear combinations of independent cell tests.

If beta,gamma>=2, in every stripe pair distinct marked directions, with one leftover if its length is odd. Within a stripe the probe is the fixed coordinate in its unmarked axis times the sum of the two marked coordinates. The two line directions are distinct so evaluation kills both. An odd stripe has length at least 3, and the leftover marked label may be chosen arbitrarily. Pair leftover stripes, selecting distinct pencil-line directions in each pair (each has at least two available distinct directions); use a product of sums of their coordinate vectors. Cross cells are zero: in same-orientation stripes, their marked labels differ, so cross entries were killed within their stripes, and in opposite orientations the cross cells are in the zero doubly-marked rectangle and the already-killed unmarked rectangle. There is at most one final singleton. Here 2M<=L (whether p=0 or p>0), so the prescribed double count is floor(L/2).

If just one of beta,gamma is zero, p=0. There is only one stripe orientation. If the positive count is 1, all L cells have one direction and M=L; no doubles possible. If it is >=2 perform the same within-stripe pairing and leftover pairing above. If both zero there are no line cells.

It remains, by interchanging axes, to consider gamma=1 and beta>=1. Then there is one marked row, w line cells there, and x unmarked rows, each containing beta line cells.
* If p=0, the lone marked-row direction differs from all beta marked-column directions. For beta=1, pair across orientations as often as possible: min(w,x) doubles, remaining singleton cells. For beta>=2 pair min(w,beta*x) marked-row cells with distinct cells of the other orientation; fill entire unmarked rows before consuming a partial row so there is at most one partially consumed row. The rank-one cross probes have the previously zero cross cells. If any unmarked rows remain, pair within each such row, then across leftover rows. Full odd rows have beta>=3 possible leftover labels, so any one fixed leftover of the partially consumed row can be paired with a distinct direction of a full odd row; if there is no such row retain it as the single leftover. This gives floor(L/2) doubles unless w>beta*x, when all opposite cells have been consumed, the exact double count being beta*x=L-M. The beta=1 case also gives min(floor(L/2),L-M).
* If p=1, the lone marked-row direction is shared by one marked column (the owner). If beta=1 all L cells have the same direction, so no doubles. For beta>=2, use t=min(w,(beta-2)*x) cross probes, each coupling a marked-row cell with a non-owner marked-column cell, consuming at most beta-2 from each unmarked row. Every remaining unmarked row still has the owner cell and at least one other marked label. If t<w, every such row has exactly two remaining cells, so pair them; the w-t leftover marked-row cells must be killed singly. The double count is t+x=(beta-1)*x=L-M. If t=w, no marked-row cell remains; pair each unmarked row internally and then pair leftover rows. An odd remaining row has at least three distinct labels and any leftover label can be chosen; the cross cells between distinct leftover labels have been killed. This gives floor(L/2) doubles.

These cases exhaust the profiles. In the prescribed ordering, all 2-dimensional cells are killed first; then all available double line probes; then the singleton probes. A prefix of any q probes has rank min(H,2q,q+D), including the last singleton if necessary. This gives a literal witness. Full generic rank equals this maximum since upper bounds were proved for generic parameters. The stated fullness criterion follows by solving H<=2q and H<=q+D. QED.

Theorem 2 (saturated case). If beta>z, put K=max(0,2z-beta), h=max(0,y-gamma), H'=hK. Then the exact generic codimension is
    H'-min(H',min(2,K)*q).
If gamma>y, the same formula with (y,gamma) and (z,beta) interchanged is valid. If both saturation cases apply, both give zero. These formulas and Theorem 1 handle every profile, including rounded budgets.

Proof. For generic distinct A directions and generic C vectors, the beta right-column conditions on one row pencil are independent up to ambient dimension 2z. A witness assigns one or two distinct A directions to each coordinate C vector until all 2z positions are used. Thus row-pencil space W has dimension K. Evaluation at ANY A direction is injective on W: if a row pencil vanishes there, it is a scalar linear form vanishing there times a constant C covector. At most one of the beta distinct directions vanishes in that scalar form; the remaining beta-1>=z C directions span C generically (all z-subsets independent), forcing the covector zero. Consequently every C arm forces its entire corresponding linear combination of row pencils to be zero, not just its single evaluation. The gamma generic B vectors span min(y,gamma) dimensions. Each owner's A-arm condition is now redundant, since its B vector's entire row pencil is zero. The remaining dimension H'=hK, and an additional A probe has rank at most min(2,K).

To attain this upper bound, temporarily replace the C-arm conditions by the stronger whole-row zero conditions. On the generic right-constraint open these conditions are equivalent to the actual C arms, as just proved. For a witness of the reduced system, specialize the beta right constraints to coordinate columns: if z<beta<2z, give beta-z columns two distinct directions (these columns vanish), and the K other columns one direction each, pairwise distinct. For beta>=2z all columns vanish already. Take the gamma B vectors to span coordinate rows. The reduced surviving matrix consists of h rows and K columns of pencil lines, distinct directions across columns. If K=1, individual coordinate evaluations are independent with one output; if K>=2 pair within each row and then pair leftover rows with distinct labels, just as in Theorem 1, giving ceil(hK/2) probes for fullness and maximal prefix rank. Although this coordinate witness need not satisfy the generic injectivity property at every A direction, the rank-open of the REDUCED system intersects the generic injectivity open on the same irreducible right/C/exterior parameter space. The rank of the right system itself is constant at the witness. Thus actual generic rank attains the bound. This avoids assuming the stronger row conditions at a special tuple where they might be false. QED.

## 3. Complete width-one formula and arbitrary-width supported allocation criterion

At d=1, matrices remain after normalizing. B-only and C-only arms fill B tensor span(C vectors) and span(B vectors) tensor C respectively. Owner A arms are redundant. After quotienting, the conormal rectangle has dimensions (y-gamma)_+ by (z-beta)_+. Each exterior A probe is a generic decomposable scalar test and independent up to the rectangle dimension (coordinate products witness). Exact codimension:
    max(0,(y-gamma)_+*(z-beta)_+-q).

Theorem 3. For ANY d,y,z and any p,alpha,beta,gamma, suppose one can divide d into positive widths d_j in {1,2}, and distribute p_j owners, beta_j B arms (including owners), gamma_j C arms (including owners), with
    sum d_j=d, sum p_j=p, sum beta_j=beta, sum gamma_j=gamma,
    p_j<=min(beta_j,gamma_j), q_j=alpha-p_j.
If each width-one/two local problem has zero codimension by the exact formulas, then the original mixed tensor has full span. This includes arbitrary slack and arbitrary local dimensions, not a finite family of specified dimensions.

Proof: support the original owners and B/C-only arms in their assigned A subspaces. Every A arm (including the p owner A arms) projects to every A subspace; those whose owner is outside that subspace supply ordinary independent A-only arms there. Thus on a fixed block, the local owner/partial parameters are freely realizable by the shared global factors. Local rank opens on that common supported parameter space are nonempty; their finite intersection is nonempty. Because actual A arms have arbitrary varying A vectors, the separate block spans are contained in the original span. This is the simultaneous supported-factor gluing argument of Abo--Ottaviani--Peterson induction. The theorem is an effective unbounded sufficient criterion (integer dynamic programming over the counts, widths and number of owners). It is not a necessary condition for arbitrary-width actual mixed rank.

At exact budget d alpha+y beta+z gamma-2p=d yz, every block must also be exact; for a 1/2-width block with m owners this forces
    y beta_j+z gamma_j=d_j(yz-alpha)+2m.
Hence one need enumerate only the integer solutions of this two-variable equation, filtered by Theorem 1/2 or the width-one formula. For p=1,d even and all widths 2, there is exactly one owner block and the other d/2-1 are pure partial-arm blocks. The pure and owner equations differ by 2. If gcd(y,z)>2 (or does not divide 2) this particular exact allocation is obstructed, not the actual mixed span. Otherwise the two sets of admissible integer B-arm counts are finite arithmetic progressions before rank filtering. A count DP decides the existence of their required sum beta; gamma follows from the budget.

## 4. Two-parameter infinite H3 sector proved by nested grids

For EVERY pair of integers h>=1,k>=7, let
    d=2h, y=k, z=k+1,
    alpha=k(k+1)-4k-2,
    beta=4h-2, gamma=4h+2.
The one-owner mixed problem in these local dimensions is full. Indeed partition d into h blocks of width 2. Use h-1 pure blocks with beta_j=gamma_j=4, p_j=0, q_j=alpha. Use one owner block with beta_j=2,gamma_j=6,p_j=1,q_j=alpha-1. These give exactly the stated sums. Both profiles are unsaturated since k>=7. In each the maximum multiplicity M<=L/2, and H=2q_j by direct substitution. Theorem 1 gives fullness for every block and Theorem 3 glues.

Now set original dimensions (A0,B0,C0)=(2h alpha,k beta,(k+1) gamma). They may be reordered; B0<C0<A0. In fact A0-C0=2h(k^2-5k-4)-2(k+1)>0 for k>=7. Also B0>=2hk, C0-1>=2h(k+1), hence (B0-1)(C0-1)>2hk(k+1)>A0. The strict H3 hypotheses hold. Moreover
    A0+B0+C0-2 = 2h*k*(k+1),
    A0*B0*C0/(A0+B0+C0-2)=alpha*beta*gamma
is an integer, so the original budget is perfect.

Split the three original axes into alpha, beta, gamma equal subspaces, of dimensions 2h,k,k+1. Put one owner in each Cartesian cell. Its local mixed count is exactly (p,alpha,beta,gamma)=(1,alpha,beta,gamma): one tangent and alpha-1,beta-1,gamma-1 independent exterior arms by the three coordinate fibers. Fibers outside the cell use disjoint owner labels, so each cell's witness extends to the common global supported factor space. The finite nonzero-minor open intersection glues the cells. This proves the actual global tangent onto, in all h,k, without computing any giant full Jacobian. If h does not divide 4, even splitting the largest original axis into uniform width-two blocks is arithmetically impossible at perfect budget: the required owners per block would be n/(A0/2)=beta*gamma/h=16h-4/h, not an integer. The nested grid theorem works regardless. This demonstrates an unbounded application distinct from simply repeating a uniform two-plane outer split. It does not assert that other previous proof methods failed on this family.

## 5. General projection obstruction and infinite failure of equal grids

For d>=2, p>=1, an exact mixed problem with d alpha+y beta+z gamma-2p=d yz can only be full if
    beta<=(d-1)z, gamma<=(d-1)y,
    q=alpha-p <= max(0,(y-1)(z-1)-(p-1)).
These are necessary conditions, not asserted sufficient.

For the first: suppose beta>(d-1)z. Choose a full owner with A vector a0. The row pencil space after the beta B-arm constraints has injective evaluation at a0: a pencil vanishing there factors through A/<a0>, and the other beta-1>=(d-1)z generic projected rank-one evaluation conditions kill the quotient row matrix (span witnessed by coordinate products). This holds on a generic open. Thus the full owner's C-arm equations force its entire corresponding row to vanish. Its A arm is redundant after B/C arms, rather than adding the expected d-1 new equations. Because at exact budget the maximum allowed count d alpha+y beta+z gamma-2p already subtracts only the two unavoidable same-owner overlaps, this costs at least d-1 beyond the budget. More formally, drop that owner's A arm; the dimension of all remaining spaces is bounded above by the expected budget minus d-1, using the standard tangent-count bound for other complete owners and the B/C overlap for this owner. Generic defect follows. The other inequality is symmetric.

For the third: on the dual residual after all full owners and all B/C arms, evaluate at a0. Its image is contained in the (y-1) by (z-1) matrix rectangle obtained by deleting that owner's B and C directions. The other p-1 full owners impose generic rank-one scalar equations on this rectangle through their A arms, independent up to the dimension (coordinate witnesses after fixing the owner factors). Thus evaluation rank <=max(0,(y-1)(z-1)-(p-1)). Each of q exterior A-only arms contributes one scalar output in this projected direction. At exact budget all d q output equations would have to be independent, so q cannot exceed this rank. Apply these tests on each of the three axes of any one-owner equal-grid candidate to rule out some choices of local divisors, instead of spending computations on structurally defective minors.

The width-two classification gives an infinite family in which EVERY equal-grid choice fails but H3 itself is true. For every prime b>=11 let sorted original dimensions (9,b,5b-7); c=5b-7 satisfies b<c<8(b-1), and S=6b, n=3c/2 integer. For a divisor grid of volume S, any local dimension 1 makes the exact grid defective (previous proof; matrix B/C arm intersections exceed the one overlap counted at the owner unless both corresponding original grid counts are 1, impossible in strict H3). With all three local dims>=2, the only factorization compatible with the original divisors is (3,b,2), since b is prime and the original first dimension is 9, and S=2*3*b. Upon orienting the local width-two direction first, y=3,z=b,p=1,beta=3,gamma=1,q=c/2-1. Then U=2(b-3), L=b+3, M=b-1 and exact expected H=2q. Since M>L/2 the actual local codimension is (b-5)/2>0 by Theorem 1. Thus no equal-grid one-owner approach proves this family. This is NOT a counterexample to H3. The original format is solved directly by splitting c into c/2 width-two blocks each with 3 owners. In each mixed problem (2,9,b), p=beta=gamma=3, q=n-3; Theorem 1 applies at full exact budget (M<=L/2). Glue. This proves rigorously that merely proving the arithmetic grid reduction cannot complete H3 and that different supported architectures must be combined.

## 6. Scope, reproducibility, references

All theorems are symbolic for arbitrary parameter values within their stated hypotheses. check.py checks the exact formula against actual literal tangent matrices over primes 1009/1013; 6086 profiles tested, 11 needed second-prime retries due accidental rank drops at an individual tuple; all reached the predicted generic rank. These checks support the derivation but are not its proof. The parameter checks for the two-parameter family and the obstructed family are included in allocation.py. No finite check alone is used to claim universal rank. The onto complex witnesses imply bounded integer factors for the official H3 proposition because a full maximal Jacobian minor has degree at most 2abc, and a nonzero polynomial cannot vanish on a Cartesian grid with 2abc+1 values per variable.

The universal arbitrary H3 proof remains OPEN in this manuscript. In particular we must show a valid allocation for arbitrary perfect budgets with nontrivial denominators and arbitrary rounded budgets, or replace supported-block gluing by a genuinely different construction. Exact arithmetic feasibility in one architecture is NOT guaranteed by global dimension count. No Lean compilation or Left to Solve submission.

References:
* S. Friedland, On the generic and typical ranks of 3-tensors, arXiv:0805.3777, https://arxiv.org/abs/0805.3777.
* H. Abo, G. Ottaviani, C. Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191 (supported specialization and mixed-space induction).
* Exact target H3: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3
* Earlier user manuscripts listed at the start, especially grid volume reduction and pair-block gluing; no claim of exhaustively checking every historical source.
