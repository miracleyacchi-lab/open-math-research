# Unbounded-density pure adjacent families with no p-versus-M gcd restriction

This extends the scaled pure-radial interval control from exact local perfect states to a true lower special-owner cell AND a simultaneous missing zero-owner cell, with one shared actual A-fiber filling both cokers. It yields nonperfect adjacent all-rank pure affine families for every reduced rational density in the stated local bands once the denominator n is sufficiently large. It removes the former arithmetic restriction gcd(p,M)|C by a small genuine positive slack offset.

## 1. Exact pure statement and arithmetic

Use any fixed even physical core W and selected half support q', outside shift J as in AOP-Certificate-UnboundedDeletion-ScaledPureRadials-Interval-Control.md. Let M,w,C=w−1 as before. Choose n≥C+M and reduced fractional part R/n with 1≤R<n, gcd(R,n)=1. If R≥2 and E1 is an actual owner W neighbor in the selected graph order, require n≥R+2 (same scaled control gate); if E1 is not a neighbor use the full relaxed n>R gate. R=1 uses the single-deletion root control. Require active H_0=(q'−1)n−R≥C. Put
   p=(M−q'−J)n+R, q=M n−p=(q'+J)n−R.
Natural p density n≤p≤(M−1)n holds under the earlier support/outside gates. Since gcd(p,n)=1, gcd(p,q)=gcd(p,M)=:g≤M. Choose 0≤ε≤g−1 with C+ε divisible by g. Then Δ=C+ε≤n−1 by n≥C+M.

There are p+1 B columns, of target defect constants D_j=C except one special column with D_*=C+ε. Define Q_{0,j}=−D_j n^{-1} mod q. This is allowed since gcd(n,q)=1. Choose Q sufficiently large in a solution class
   p Q≡Σ_j Q_{0,j} mod q.
A solution exists because g divides (p+1)C+ε (mod g this is C+ε). Choose positive missing counts L_j≡Q−Q_{0,j} mod q summing Q, distributed evenly among the residue-compatible values as in the preceding pure-grid proofs. Define Q_j=Q−L_j, B block widths
   m_j=(n Q_j+D_j)/q.
These are positive integers for large Q and all grow. Let
   a=n Q, b=(p a+(p+1)C+ε)/q, r_*=p Q.
The exact pure lower rank is r_*, upper r_*+1, proved below. Their expected real rank satisfies
   r_* (a+b+C)−Mab=−(C+ε)Q,
   0<(C+ε)Q≤(n−1)Q<a+b+C,
so these are truly adjacent. Thus all-rank expected dimension follows by deleting/appending. We do not assume gcd(p,M)|C; the chosen actual slack ε bridges it.

## 2. Same physical coordinate grid, local signed counts

Use Q A blocks of width n and p+1 B blocks m_j, one missing cell per row with disjoint missing counts L_j as before. Put one genuine point in each remaining cell. Each row has inclusive P=p, col j inclusive Q_j. Present local lower slack D_j−C equals 0 except ε in special col; missing local slack D_j. Each row has total old expected deficit Δ.

All nonspecial present cells are perfect, actual full by the scaled pure-radial interval local theorem (or the one-deletion root theorem for R=1). If ε=0, or if the special column is missing in a given row, that row has only one deficient cell. The true projected natural-density packet theorem gives its independent lower rank and completion by adding one actual A fiber (its deficit ≤n−1), exactly as in the earlier one-missing-cell pure proof. These row rank-opens are already established.

The essential row case is ε>0 with special cell present and one normal cell missing. We construct their actual simultaneous old lower and combined new shared A-arm rank using the SAME scaled radial graph and a common finite scale parameter. The special owner lower coker ε need not have arbitrary relative projections.

## 3. Common radial graph and exact split arithmetic with arbitrary residual tokens

Fix such a row. Use the genuine scaled-deletion graph of the interval theorem for its p old W×A_n radials: selected q' half support E_z,e_z, actual Fourier graph eigenmarks with D the q'-th root of A forward cycle; coordinate true owner E0 a0 designated as the special present cell's owner; other genuine added radial labels (E0+λ_i e0)a_(L_i) at times L_i=floor(i n/R), and outside kills (remove J outside words as before). The λ_i are the shared scale choices below. For R=1 there are no extra deletion marks beyond the owner, as in the single-deletion theorem. This actual graph and ALL its old labels are chosen ONCE for this row, common to both cells. The independent graph/deletion rank and exact true owner residual dimension n+C were proved in the scaled theorem for all finite nonzero λ_i and are independent of either cell's packet parameters.

In each cell fill removed outside coords by J m true external A fibers, then quotient them; m denotes that cell's B width. The active old quotient now has n+H_0 rows. The special cell has true owner; its active external count is
   α_s=q'm−d_s,  d_s=(R m+n+C+ε)/n.
The missing cell has NO owner; its active external count (all Q_j A fibers less outside) is
   α_m=q'm−d_m,  d_m=(R m+C)/n.
These integers follow by the literal signed counts and outside allocation. All widths grow with Q, so d_s,d_m large; R<n ensures d<m in each. In each use full transport m labels per slot z≥1 and m−d actual labels in slot0, initially arbitrary invertible transport matrices as rank-minor specialization and eigenbasis pure realization at the end, exactly as scaled theorem. The dual recurrence is F_(t+1)=S F_t+U_t, F0=Fn=0, U_t in first d-control block, S cyclic shift by d (each cell has its own m,d,S). Owner radial E0 a0 killed throughout, including in the missing cell, where it is just an external B radial.

Allocate ε distinct A time indices for special residual detectors and C other distinct indices for missing detectors, all in t=1,...,n−1 (possible Δ≤n−1). Let ε_i and c_i be their respective counts in the state times of segment i, t=L_(i−1)+1,...,L_i for i<R and t=L_(R−1)+1,...,n−1 for final; for R1 all t1..n−1 form its single segment.

In special cell use the owner detector allocations of the scaled theorem (A outputs, extra W outputs on first/last or smallest-threshold segment when E1-neighbor, exactly n+C assigned detectors). Increase every segment's token dimension f_i by ε_i to leave residual tokens there. Total special token target =n+C+ε. For R1 use same one-stream root-control with f_1=n+C+ε and original owner detector construction; leave ε coordinates unused. In the missing cell there are no owner detector constraints; choose segment token dimensions f_i^m=c_i, total C (some zero allowed).

For R≥2 in EACH cell construct its thresholds
   D_i=i m+Σ_(a≤i) f_a−L_i d,
using its own f,d. Both have leading fractional term frac(i n/R)d with an error bounded by n+C+ε or C respectively, because n d=R m+Σ f. For sufficiently large m their sorted order is the SAME order of frac(i n/R) in both cells, all thresholds separated from each other and endpoints by more than twice the total token dimensions plus one. Thus choose SAME genuine old extra radial label coefficients
   λ_i=ρ^{−(2j_i−1)}
for small positive common scale ρ, where j_i is the threshold rank. In each cell choose its own block diagonal M0^* on its tail controls, group g scale ρ^{−2g} times fixed invertible block, complement scale1. The exact normalized deleted-radial equations are those proved in scaled theorem; both cell limits as ρ→0 give their desired split thresholds, with the same physical old marks. No assumption that the two widths have identical numerical thresholds, only proven identical rank ordering.

The split arithmetic now gives in the special cell total n+C+ε independent token coordinates, and in the missing cell total C; token state supports within each cell disjoint as usual. Zero token count in a missing segment merely makes its state supports zero, with the same exact split row equations. The owner puncture outputs of the special cell can be assigned n+C independent detector coordinates using exactly the earlier scaled theorem instructions (including complement detector for E1-neighbor in smallest-threshold segment, or its absence). Leave precisely ε_i unused token coordinates in each special segment; all other token coordinates killed by owner outputs. The bounded errors in thresholds and large d guarantee the same state/support and z1 complement inequalities even with the extra ε allocations. Thus the LIMIT old special annihilator has dimension ε with free residual tokens so allocated, and the LIMIT old missing annihilator dimension C. This uses exact independent owner detectors, NOT an assertion of independent arbitrary coker planes.

## 4. The actual shared extra A-fiber kills both sets of residual tokens simultaneously

Choose SAME new physical W label E0 in both cells. Its new B components b_new,s and b_new,m are independently selectable in the respective B blocks. No other new directions needed. In dual equations a variation along A basis vector a_t of this SINGLE shared fiber gives
   F^s_t(b_new,s)+F^m_t(b_new,m)=0,
because W=E0 and both B components belong to this same A velocity; quotienting filled outside rows does not change this equality. This is the actual combined equation, not two independent extra A fibers.

For special cell residual tokens assign each of its ε unused detector coordinates to a distinct one of the chosen ε time indices in its segment. Each F^s_t is a coordinate copy of the segment token space in a state block, and all these state blocks are disjoint. Thus choose b_new,s on each such block to read its assigned remaining token, and zero on all other residual token coordinates in all other time blocks (values on already killed owner coordinates immaterial). Similarly choose b_new,m on its disjoint state blocks to read the C chosen missing tokens exactly at its chosen time indices, zero at other times. The two time sets are disjoint, so the combined equations above, after all old limit equations, kill each remaining token separately. Both B vectors are actual; the physical W label is the SAME E0 and the A velocities are common. This proves the augmented BOTH-cell limit annihilator is zero.

All exact dual equations at finite ρ, including these new shared-column equations, after legitimate deletion-row normalizations have the finite limits just analyzed (special owner outputs normalized and chosen as in scaled theorem; missing has none). Hence some augmented full-rank minor is nonzero at limit and therefore nonzero at some sufficiently small finite common ρ. The old individual limit systems have coker dimensions exactly ε and C, so their rank minors give at least those expected lower ranks at finite ρ; their actual column counts give the matching upper bounds. All these nonzero conditions intersect for small finite ρ. At that actual ρ all shared old radial labels are finite genuine pure; true owner tangent rank intact. As in the control proof, perturb the remaining arbitrary invertible packet transport matrices within their fixed dimensions in both cells to the dense diagonalizable invertible loci while retaining all these rank minors (same fixed old physical row graph). Changing each packet's column basis to eigenvectors gives genuine pure fibers E_z+μ e_z in both cells. New shared A-fiber label E0 and the actual chosen B components unchanged. Thus the old exact lower ranks and genuine JOINT augmented full rank are true finite physical statements.

For R1 precisely the same proof uses the single-stream recurrence with no scaled deletions: owner puncture detector construction leaves ε coordinates (r_0+ε-dimensional token interval), missing zero-owner recurrence leaves C. A chosen time block assignment as above and combined extra equations prove actual joint rank, with only transport eigenbasis perturbation required. All large-m count/support gates ensure disjoint state blocks and actual pure graph, unchanged by the added O(C+ε) token dimensions.

## 5. Global simultaneous pure ranks

For each row separately the above witnesses give actual independent ranks of its deficient cells and actual full rank after adding the ONE shared A-block fiber into their direct sum. The joint rank condition is a nonempty polynomial rank-open (old individual ranks and combined augmented rank). The physical row graph labels were chosen ONCE, special owner actual, missing none, external A labels from disjoint other-column points independently selectable, and same new W label with its actual B components. Thus each such rank-open pulls back nonemptily to the full global pure point parameter product with one common new W label and all new B components. Include every separate perfect present cell's actual rank-open by the true local theorem. Irreducibility gives simultaneous nonempty intersection. No separate local coker independence assumption or per-row different final W label is used.

The pure tangent span at this coordinate grid decomposes as the direct sum over cells and rows as proved in earlier pure theorem. The old rank is expected independent, with exactly ΔQ total coker. New point A velocities split independently across rows, and the verified JOINT rank in each row fills its deficient direct sum (perfect cell components vanish). Thus the single genuine shared point's full tangent fills the global space at r_*+1. Exact critical arithmetic §1 completes all ranks.

This proves an affine nonperfect pure adjacent-critical family for EVERY reduced p/n in the stated denominator-unbounded density interval with sufficiently large denominator, without the former gcd(p,M)|C restriction. Explicitly, q' may be as small as the retained half-star count u+v and J ranges over all old outside coordinate capacity as before. For fixed even core these are genuine affine families at individually specified rational slopes, not all integer pairs near a real aspect. The n=R+1 special case with E1 neighbor still excluded (unless the complementary orientation gives a separately covered affine family); no arbitrary odd core or global AOP closure is asserted. No Lean or novelty-priority claim.
