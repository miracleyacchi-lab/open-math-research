# RECT-H3: complete ternary boundary and parity-free rounded routing; exact rank cost for nested stars

2026-12-15 JST. Paper-level continuation of RR-1 and G1–G4/G3R. No Lean or official submission. Target strict H3, 4<=a<=b<c<(a-1)(b-1), L=a+b-2, R=ceil(abc/(L+c)), E=ab-R, and sigma=RL-cE, 0<=sigma<L+c. Proof uses all R actual radial pairs. Sources and exact fixed dependencies are in DEPENDENCIES.md.

## 1. G7: exact fixed-rank cost of any subset of ordered bidirectional stars

This strengthens G1 for the graph architecture actually used in the literal tangent degeneration. Let a group have t labels 0,...,t-1, a selected set I of leading-star positions, all t diagonals, and both ordered crosses (i,j),(j,i) for i in I, j>i. The cost is independent of ambient dimensions once the rank r>=1 of the fixed matrix is specified. Project each pair's variables to the r-dimensional effective spaces modulo its radicals, leaving free affine kernel variables. The effective bilinear pairing is nondegenerate.

Process labels in increasing order. At each point record p,q, the ranks of the prior selected centres' first and second vector spans X,Y. All selected centres annihilate each other and therefore X is perpendicular to Y; p+q<=r. Put k=r-p-q. All current first and second vectors must annihilate Y and X respectively. This costs p+q. On the quotients Y^perp/X and X^perp/Y the pairing is nondegenerate of dimension k. Their current pair must have zero evaluation (diagonal).

If the label is NOT a selected centre, the state is unchanged. The additional diagonal costs 1 for k>0 and 0 otherwise (the nonzero bilinear polynomial has hypersurface zero set). Thus the cost is p+q+1_{k>0}.

If it IS a selected centre:
- Both quotient vectors zero: next state (p,q), cost p+q+2k.
- Exactly first or exactly second quotient vector nonzero, possible iff k>=1: next state (p+1,q) or (p,q+1), cost p+q+k=r.
- Both nonzero, possible iff k>=2 (orthogonal in the nondegenerate quotient): next state (p+1,q+1), cost p+q+1.

These are actual nonempty locally closed strata in the fibers over each allowed prior configuration. For the last stratum, each nonzero first vector leaves a nonempty punctured hyperplane of dimension k-1 for the second. All affine lifts have p+q free parameters; no assumptions of random independent crossing equations. Hence the dimension of every path stratum is exactly 2rt minus the sum of these costs. There are finitely many paths, and their union is the entire closed graph zero locus. Starting at (0,0) with value zero and retaining the minimum accumulated cost for every next state, the final minimum is the EXACT codimension C_I(r). This is valid for every t,r and I, including empty I (cost t), singleton stars and complete rectangles. The state space is polynomial in r and t. It improves G1 whenever this exact cost exceeds t+e-min(e,delta_t(r)); the earlier bound still follows by G1. Turning all stars on reproduces the complete rectangle formula.

Consequently for an owner group of size s, quotient A=a-s,B=b-s,N=R-s, and vertex-disjoint external groups indexed j, arbitrary selected star sets I_j, the exact fixed-form cost for actual generic factor incidences is N+sum_j(C_Ij(r)-t_j). A sufficient generic scalar-kernel dimension bound is max(0, 1+ max_r{r(A+B-r)-1-N-sum_j(C_Ij(r)-t_j)}). This follows from the rank-stratified incidence argument in G1; NOT an exact generic kernel formula without a matching lower bound. All rank opens for different sender lists coexist, because each is nonempty in the same irreducible parameter space. This removes the excess loss from estimating all possible subsets by the same full-rectangle penalty. It does not itself prove existence of universal routing.

## 2. G5: the ENTIRE strict layer E=3L-6 (no congruence, parity, or budget gate)

Here t=3. The previous G3 covers R>=3c or R<3c with 2 dividing 3c-R. It remains to prove the genuinely nondivisible case n=3c-R=2u+1>0. By G3 §3.1 a>=7, L>=12, R>=L+1. Put v=c-u-1. Use u singleton owner groups, one pair owner group, and v triple owner groups. Total actual labels =u+2+3v=R. The pure scalar dimensions (RR-1) are D_1=2(L-3), D_2=L-4, D_3=0. Each triple supplies one ordered star of two edges (weight 1) and one of four edges (weight 2), the pair supplies one weight-1 star. Weights are half the number of directed crossings.

Set H=L-3, m=ceil((L-4)/2)=floor((L-3)/2). Give the pair source one last (weight-1) star in each of m DIFFERENT triple groups. The group-count constraint m<=v follows as follows. The budget sigma=6c-(2u+1)L>=0 implies u<=3c/L. As b>=a and c>=b+1, c>=L/2+2. Then
    v=c-u-1 >= c(1-3/L)-1 >= L/2-1/2-6/L >= L/2-1,
where L>=12. Since m<= (L-3)/2, m<=v.

Remaining weights for singletons are v copies of weight 2 and v-m+1 copies of weight 1 (including the pair's own offered star). For u singleton bins of exact demand H, the total capacity is sufficient:
    uD_1+D_2 = 6v+2-sigma <= 6v+2
and RHS and uD_1 are even, hence uH+m<=3v+1. If H is odd (L even), there are also at least u weight-1 stars, since m=(L-4)/2 and
    c-m-2u >= c(1-6/L)-(L-4)/2 >= 1-12/L >= 0.
If H is even, no weight-1 parity requirement. Allocate exactly min(v,u floor(H/2)) weight-2 stars among singleton bins, any distribution with <=floor(H/2) per bin. Fill residuals with weight-1 stars. Number of ones needed is max(u(H mod 2),uH-2v), at most v-m+1 by the inequalities. No self-donation: singletons supply no stars, the pair gives only to singletons, triples to singletons or pair. A triple can contribute both stars to one singleton, or separately to different components; no issue of unused capacity, even exact budget.

Now verify all rank strata on actual scalar factor data. For a singleton, A=a-1,B=b-1, its ordinary crossings number e=D_1=2(L-3), all disjoint external donor groups. For a two-label star cost beyond diagonals is 1 at rank2, 2 at rank>=3; for weight-2 (two-leaf) star cost beyond diagonals is 2 at rank2, 4 at rank>=3 (G1 exact star cost or G7). If both stars of a triple are used by that singleton, their graph is the complete 3x3 rectangle: loss from its e=6 edges at ranks 2,3,4 is respectively 4,2,1, and zero for r>=5. Thus for any singleton list the total loss relative to e is bounded by 2e/3 at r=2, e/3 at r=3, e/6 at r=4, zero at r>=5. Check:
    (A-2)(B-2) >= 4(b-3) >= 2L-8 >= 4(L-3)/3;
    (A-3)(B-3) >= 3(b-4) >= 3L/2-9 >= 2(L-3)/3;
    (A-4)(B-4) >= 2(b-5) >= L-8 >= (L-3)/3.
All inequalities use a>=7, b>=(L+2)/2, L>=12. At rank1 radial count R-1>=A+B-1=L-1 suffices without crossings. G1/G7 incidence bounds therefore give zero on each singleton.

For the pair, A=a-2,B=b-2, all assigned m stars are disjoint external size-two groups. They yield 2m>=D_2 directed edges. At rank2 loss=m<=(L-3)/2 <=3L/2-9 <=(A-2)(B-2). At rank>=3 no loss. Rank1 excluded by R-2>=A+B-1=L-3. Thus its scalar kernel is zero. Triple kernels were zero at the start. All local nonempty opens intersect.

To ensure this is a real tangent witness rather than an abstract assignment, specialize each group to its own third-axis basis vector e_j; perturb the ith owner to e_j+epsilon^(i+1) e_target if its leading star is assigned (0-based i), leave unassigned owners unchanged. For any pair of labels i<k in one group, the two literal first/second-arm equations subtract to give tests of the conormal on z_i-z_k against x_i,y_k and x_k,y_i. Divide by epsilon^(i+1) for each assigned leading star; at zero they give exactly the allocated directed equations, even when the donor's own pure kernel is positive. Together with zeroth-order owner conditions these kill all scalar kernels. A full minor of the augmented row system persists at some epsilon!=0; the added rows were actual row consequences there, hence the original tangent system spans. All actual R labels used. Degree <=2abc of a nonzero tangent minor yields the official finite integer grid by repeated univariate interpolation, as in RR-1 and G3. QED.

Example (7,13,16): L=18,R=43,E=48,3c-R=5, u=2,v=13, m=7. The old rounded owner count 3 failed 3L<=3c (54>48); the mixed construction succeeds. Example (8,60,99) has exact sigma=0 and odd 3c-R; no slack was needed. These illustrate the general argument, not finite exceptions.

## 3. G6: remove ALL parity restrictions in the G3R rounding relaxation, for every t

Theorem. In the strict equality layer E=t(L-t+1), 2<=t<=a, if R>=tc or if
    u=ceil((tc-R)/(t-1)), R<tc, and u L<=tc,
then H3 holds for every parity of u,D=(t-1)(L-t). No additional lower bound on u. In particular this replaces the G3R restriction "D even or D odd and u even >=4" by a single ownership-budget inequality.

Proof. G3, G3R, and G5 handle t=2,3, D even and D odd with u even>=4. For D odd and u even with u<4, t is even, L odd; n=tc-R is even (ab and E even). If u=2 and t>=6, n<=2(t-1) and strict slack sigma=t(t-1)c-nL<L+c imply c<(2t-1)L/(t(t-1)-1)<L/2, impossible. For t=4,u=2, n=4 or 6; n=6 divisible already G3, n=4 gives c<5L/11<L/2. Thus only odd u remain. For t>=4 even, u=1 would give n<=t-1 and c<tL/(t(t-1)-1)<L/2, impossible. Hence odd u>=3.

As in G3R retain all R radial labels; only R'=tc-u(t-1)<=R owners participate initially. With v=c-u, D odd, C=t(t-1)=2T even, uD<=vC implies uD+1<=vC. Allocate consecutive sender bins in half-star units with lengths D/2 for the first u-1 bins and (D+1)/2 for the last unmatched bin. All receiver blocks have integer capacity T. Odd cuts are precisely cuts between the paired bins (1,2),(3,4),...,(u-2,u-1); all other cuts including final cut are integral. Each ordinary bin length >=3T by G3 t<a/2. At odd cuts reserve last weight-1 star, allocate remaining weights 2,...,t-1 as in G3 §3.3, including its two missing subset sums corrected by the adjacent block's last-star transfer. This operation affects only the paired bins; the unmatched bin has no half-integral boundary.

If u>=5 there are at least two shared stars for paired sources. Cyclically permute these as in G3 so every pair's bridge is clean. The unmatched bin receives D+1 ordinary crosses. Its base number of blocks meeting it is at most ceil(L/t): the length in block units is L/t-1+1/(t(t-1)), and L odd,t even implies L/t has nonzero fractional part with distance to next integer >=1/t>1/(t(t-1)). Thus rounding the bin up by this amount cannot increase the block count. (An interval of length ell meets at most ceil(ell)+1 blocks.) The other bins have the same base count and at most one moved size-two star.

If u=3, there is only a single reserved shared star in the odd cut block of the first two bins. Choose a block wholly within the unmatched third bin, which has length >=3T and thus at least two such blocks. It contains its full star set. Swap its weight-one star with the reserved shared star: the pair now shares the star from the wholly-unmatched block, and the unmatched bin receives the old reserved star as an ordinary weight-one star. This new bridge is outside both first two bins' ordinary graphs, including moved stars: the moves are only in an adjoining block at the odd cut, whose distance to the third bin is at least D/2>=3T. The unmatched bin gets exactly D+1 ordinary crosses (one small star removed and one added), and at most one extra size-two graph. Its new extra star is on a different receiver group. The paired bins retain D-1 ordinary crosses each. The swapped bridge is clean; no simultaneous specialization of user data is required.

All rank gates follow from G3 §3.1: for r>=2, base loss <=ceil(L/t) delta_t(r); at r=2 the spare margin is at least t-1>=3. At r>=3 an extra size-two star and G2's normalized bridge cost no extra loss; rank2 each costs at most one. Rank1 already excluded even after one radial label is replaced in the bridge specialization. The unmatched sender's scalar incidence projective bound is negative since it has D+1 crosses and the same loss margin. G2 kills each pair of residual lines, as in G3. Receiver scalar kernels are all zero at the equality layer; the actual leading-star perturbation and integer grid argument of G3 then apply exactly, promoting unused radial labels to full owners after the construction. QED.

Examples beyond old parity gate: (9,16,18,t=4): u=3, D=57, slack tc-uL=3; (10,47,69,t=4): u=5, slack=1; (13,36,40,t=6): u=5, slack=5. All are strict H3 formats.

## 4. Remaining obstruction

G5 covers all t=3, G6 the parity restriction at every t under the rounded budget, G7 supplies a sharper exact local scalar cost. None proves the remaining rounded budgets uL>tc for t>=4, nor general non-equality layers. E.g. (a,b,c,t)=(9,12,13,4) is strict, L=19,R=44,E=64, u=3 then uL=57>tc=52. This is a counterexample to automatic feasibility of this owner-budget scheme only, not to H3. General overowned receiver K<0 and arbitrary global allocation remain open. Dependencies include earlier mathematical proofs, not all archives independently re-audited. No claim of literature-wide novelty, Lean verification or official acceptance.
