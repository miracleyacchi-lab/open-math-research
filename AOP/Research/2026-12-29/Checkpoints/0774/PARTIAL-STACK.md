
# Partial genuine single-source portal stack rank >= 2 floor(k/10), k>=50

Status: mathematical progress on a uniform geometric joint-rank obstruction, not a full solution, not Lean. This extends the independently audited typed fixed-path proof to several receivers and their common source simultaneously; it proves a lower bound on an actual joint stack, not merely separate individual surjectivity. It concerns the floor-critical uniform family underlying SOURCE.md.

## 1. Statement and parameters

Let k>=50, a=3k-1, c=d=6k+1, s=18k³-3k²-2k, h=3k²-k-1, L=12k-4, q=10k-3, g=2k-1=L-q, and W=K^a tensor K^a tensor K^c over characteristic zero (work over an algebraic closure). Put m=floor(k/10), u=6m+1, T=5m+1. Select the singleton v0 and m of the k five-edge receiver paths from the actual star portal. We prove that at generic common original s core points, the stack of their terminal maps

    K0 -> direct_sum_(i=1..m) C_i,   z -> (A_{i,terminal}(z))_i

has rank exactly 2m. Thus the full physical star portal rank is at least 2m with fixed source label e0+sum_(selected i) e_terminal(i), other receiver coefficients zero. Full affine tangent rank at these generic data is at least s(d+L) - (g-2m); no claim that the remaining defect is exactly g-2m or that all further moves fail.

The u local slots consist of the singleton and the total 6m receiver vertices. The T local extra sites consist of x and the 5m path edges. Every remaining labelled pure core point is simple/neutral when probing this restricted local configuration. This is legitimate because split-axis replacement directions provide the full d tensor S fiber of every core point, independent of its own actual label. Every local ordinary group has exactly h sites.

## 2. Reuse the typed C′ block proof: capacity for u local slots

Use the same C=C0 direct sum E_1 direct sum...direct sum E_k decomposition of the actual third core space, dim C0=1, dim E_b=6. The same reserved/nonreserved sets R,N of sizes k and 2k-1 in both A and B, with one distinct r_b in R per E_b, are used across all local slots. Assign the h ordinary sites of EACH local slot into the E_b with h_b=a in k-1 blocks and h_b=a-1 in one fixed block, so sum h_b=h. Fix the same A/B types in each block, one designated special A label with B_{r_b} nonzero, as in the independently audited general fixed-path proof (the two inputs to that audit are source SHA e0fc8fc7786b78e6e14cae88c174b452f39daddb0ca53dc2a690a639b5f7f734, audit SHA 207aae007c0903d45baf4672b06bd93091697e7b70e4d259d1903ba4fa0ba4ca). All ordinary points of these u local slots are constrained; all off-local core points are assigned as neutral simple labels, not required to obey the on-local A/B type.

Set the SAME total numbers as before:

    H0=h+q0=3k²+4k-4,   q0=5k-3,   L0=6k-4,   g0=L0-q0=k-1,
    s0=a²-H0=6k²-10k+5,
    s_b=6a²-6h-(2a-3)h_b-5.

Their sum is s. All T local extras are assigned nonzero marks in C0, with AB initially unrestricted. The remaining s0-T C0 simple labels have arbitrary AB marks and C0. In each E_b the u h_b assigned local ordinary sites have the same A/B type constraints as the one-path proof, and remaining s_b-u h_b are neutral simple labels. Fix exactly n_last=6(a-1)-(h_b-1) of these latter labels in row r_b tensor B0 tensor E_b, others A0 tensor B tensor E_b. All counts nonnegative: s0-T>0 since T<=k/2+1; for E_b,

    s_b-u h_b >= 2a²+a+1-(6m+1)a = 2a²-6ma+1
              >= a(2a-(3/5)k)+1 > 5a-4 >= n_last.

Here m<=k/10 and k>=50. There are enough original off-local labels to distribute in these neutral categories because the full s total, all local ordinary groups and prescribed T local extras are counted exactly; no neutral label is duplicated.

For any one fixed local slot and E_b, the previous audited typed proof's own tangent, auxiliary E-fiber, and reserved-line constructions depend on h_b,h and the given types, not the number of other local slots. In particular the same disjoint 2x2 tile packing leaves at least floor((k²-21k+31)/2) completely empty shared tiles, each quotient dimension≥16. The ONLY increased population in the proof's other-slot ordinary-simple stage is now (u-1)h_b=6m h_b<=6ma. The existing empty shared tile capacity still dominates:

    16 floor((k²-21k+31)/2) >= 8k²-168k+240
                              >= (8-168/50) k²
                              > (3/5)k a >= 6ma.

All other-slot typed simple labels can thus be placed as independent pure vectors in these empty N x N tiles exactly as in the previous proof. Other-slot and auxiliary specials may temporarily use zero B reserved coordinate and be perturbed within their fixed linear closures afterward, preserving rank and satisfying the required open nonzero condition. The same n_last neutral row-r labels then fill its nonreserved complement (all other coordinate-witness points there have A in A0), and remaining neutral A0 labels fill that complement by the same dimension count. T+simple rank is exactly

    6h+(2a-2)h_b+s_b-h_b = 6a²-5.

The full rank and universal reserved-cell-only-one-line condition identify the local quotient at every slot and E_b with E_b/ell_{v,b}, exactly dim5. This argument remains a separate nonempty rank-open witness for each slot/block on the SAME constrained parameter space of all local ordinary and neutral labels. All finite opens intersect there, just as independently audited before.

The line variables ell_{v,b} are free: for each receiver path impose six independent lines at its six vertices, simultaneously all m receivers and all k blocks. The singleton has any nonzero line in each E_b. Impose every local extra AB product (including x) has nonzero coefficient at every reserved (r_b,r_b) cell. These are nonempty dense opens for the relevant mark variables. Then each receiver's E_b path matrix is the same actual 30-by-30 isomorphism via the six-line relation calculation. The source E_b directions map onto the singleton E_b/ell_{0,b} (nonzero reserved coefficient, ordinary quotient as above). There is no C′ contribution to receiver cokernels. These statements concern the common physical extra AB marks; the C0 proof below supplies the simultaneous receiver stack rank.

## 3. C0 coordinate witness with source portal cells

Let n=|N|=2k-1. Assign the T local extra core marks, including source x, to pairwise distinct diagonal AB coordinates (i_j,i_j) from N, all with C mark in C0. The source index is i_x. There are enough centers and another nonreserved u0 outside them because T<=k/2+1<n-1 for k>=50. Each extra's actual C0 tangent star excluding its radial has L0=2a-2 cells. Distinct centers imply that their pairwise intersection consists of exactly the two cross cells and there is no triple intersection. Their union thus has T(2a-T-1) cells. None of the star cells is any of the T radial extra centers. In addition retain the k designated special cells (u0,r_b), one per C′ block, outside all stars. The union plus these special cells fits H0:

    T(2a-T-1)+k
      <= (k/2+1)(11k/2-4)+k
       = 11k²/4+9k/2-4
       < 3k²+4k-4=H0,

since T<=k/2+1 and T(2a-T-1) increases for these T; the difference is k²/4-k/2>0. Fill the retained set to H0 cells using nonreserved-nonreserved cells excluding the T centers. This is possible because n²-T>=4k²-(9/2)k>H0 for k>=50, so the union with all such eligible cells is large enough. The complement has s0 coordinate cells, exactly the T extra centers plus s0-T neutral C0 coordinate marks. This realizes the prescribed S0 as their span, with actual independent radials. All T projected C0 star directions remain in W0/S0.

Choose 2m distinct nonreserved column indices j_1,...,j_{2m} outside ALL T centers. Choose u0 outside centers as above (it may also be outside these column indices, since n-T-1 >=(3/2)k-3>=2m). Define the portal cells

    p_l = (i_x, j_l),    1<=l<=2m.

They are distinct cells of the source star, hence retained. Neither their row nor their column is any RECEIVER edge center. Consequently no portal cell belongs to any receiver edge star. They also are not designated special cells, since those have reserved column and non-center row.

For each receiver separately, use exactly the previously audited five-edge C0 star matching: for edge j=1..5, allocate (6-j)g0+2 columns left and jg0 right (g0=k-1). Both endpoints have at least two allocations; place overlap pairs with each adjacent edge away from the common vertex, then all remaining star cells can be assigned to meet the counts. The only possible row collisions in a path are adjacent star intersections and are avoided this way. Nonadjacent intersections have no shared vertex, hence no row collision. Each nonterminal slot obtains exactly q0 matched cells, terminal q0-2 matched cells. For the selected receiver i, set its terminal's last two quotient rows to p_{2i-1}, p_{2i}, rather than arbitrary leftover nonreserved cells. These rows are retained and unassigned by ALL receiver columns. At every receiver slot choose its C0 quotient rows to be precisely these matched cells (plus those two terminal rows where indicated).

The path matrix on the matched rows and 5L0 domain star columns has a perfect matching. At each fixed cell the source/row incidence is a subgraph of an alternating path, hence forest; a perfect matching is unique by no alternating cycle. Thus the determinant is a signed unit and the actual path is injective. Its two extra terminal rows are zero on every path tangent column. As the full C0 target dimension is 5L0+2, these two coordinate functionals IDENTIFY its two-dimensional cokernel, rather than merely a quotient or candidate rows.

For singleton v0 choose q0 retained quotient rows entirely from the source star, explicitly excluding all 2m portal cells. This is feasible since L0-q0=k-1>=2m. The source C0 tangent projects onto these q0 rows, and each of the 2m portal unit vectors is in the singleton kernel. Thus moving the SAME source point's split-axis label to

    e_v0 + sum_(i=1..m) e_terminal(i)

sends these portal unit vectors in the source K0(C0) to the exact independent standard coordinates of the m receiver cokernels: portal p_{2i-1},p_{2i} are the two coker row functionals at receiver i. The other receivers' coker coordinates are distinct cells. This is a genuine joint projection onto all 2m target rows in this C0 coordinate witness, not just individual maps. It uses one physical split-axis source label, not separate point copies.

## 4. Realize every chosen C0 quotient with the SAME typed ordinary labels

At each local slot (including singleton) fill precisely its h retained cells NOT among its chosen q0 quotient rows using its h ordinary AB directional fibers coming from C′ marks. First assign that slot's designated special ordinary label from E_b to retained cell (u0,r_b), using A=e_u0 in N, B=f_r_b with required nonzero own reserved coordinate. All designated cells distinct and outside the quotient row choices (those lie among stars/portals, and designated cells outside stars).

Other retained N x R cells are supplied only by stars and number at most T k, and likewise retained R x N cells. Those not chosen as quotient rows must be filled by appropriate nonspecial A or B labels. The total number of eligible nonspecial labels of each respective type is at least (3/2)k²-2k, as k blocks of h_b=a or a-1 ordinary labels were distributed with the old type counts. Each target exclusive coordinate forbids only labels from its own reserved-coordinate block, at most a labels. The number of previous exclusive assignments of that type never exceeds T k <= k²/2+k. Thus even after subtracting the forbidden block and earlier assignments the compatible labels are available:

    (3/2)k²-2k - a - (k²/2+k) = k²-6k+1 >0.

This proves the greedy assignment for both exclusive types without independently changing any already fixed point types. All remaining retained unfilled cells outside the q0 chosen quotient rows are N x N, and all remaining labels allow these. Exactly h cells are filled, because H0-q0=h and the special/exclusive choices are distinct. Hence the chosen coordinate quotients are the actual quotient by ordinary AB core fibers of the same typed sites; C′ E coordinates may be arbitrary at this C0 witness. No S0 coordinate or extra center is filled by an ordinary quotient direction.

This constructs maximal ordinary rank in C0, all selected receiver C0 path injections, and the exact joint source rank q0+2m in the combined quotient (onto singleton plus those m receiver C0 cokernels). The source's actual C0 tangent basis is the source star directions; no independent replacement of its coefficient copies occurs.

## 5. Common constrained open and resulting actual rank

The parameter constraints in Sections 2–4 are one irreducible product of the fixed vector linear spaces for labelled marks, with appropriate nonzero subsets. All E_b local rank claims use separate witnesses but within this identical product closure. Rank openness follows by polynomial matrices in the original vector spaces, requiring the maximal S and ordinary ranks in addition to the combined ranks. The C0 rank witness also belongs to this same product and respects all ordinary A/B type constraints including the specials. Initially extra reserved coefficients are zero at the coordinate diagonal marks. They are unrestricted AB variables, so the dense open of all of their nonzero reserved coefficients intersects the witnessed C0 rank-open. Likewise all E_b rank-open conditions and the free independent receiver special-line opens intersect it. At a common tuple all ranks asserted in Sections 2–4 therefore hold simultaneously. This explicitly uses ACTUAL shared core vectors and common S, not independent surrogate quotient maps.

At such a tuple the split of core coordinates into C0 and E_b gives an exact direct sum decomposition of S, ordinary tangent images, and source/edge tangent columns, as all their own C marks each lie in one summand. In C0 each receiver path injects, cokernel2, and the source C0 map is onto singleton and the 2m receiver cokernel rows, rank q0+2m. In each E_b every receiver five-edge path is an iso and the singleton quotient receives source rank5. Thus over the whole shared core quotient, each of these receiver paths injects on its 5L actual domain columns, and the same physical source mark has combined rank

    (q0+2m)+sum_b 5 = q+2m

in singleton plus the m receiver cokernels. Its rank is maximal in that local target, regardless of the remaining source kernel directions. This proves the stacked terminal map on K0 has rank2m whenever the other rank preconditions hold.

## 6. Connect to ALL k receivers in the unrestricted parameter space

The local proof above need not and does not specialize every receiver simultaneously. Instead regard the selected local graph's original polynomial tangent matrix: the u selected split-axis positions contain the u copies of all s pure radial directions (always physically supplied by split-axis replacements), their h ordinary groups, m actual five-edge path domains, and the one source with the fixed terminal mark above. The specialized witnesses give actual rank

    u s + u h L + 5m L + q + 2m

for this matrix. This rank is a nonempty polynomial-open condition of the full unrestricted s labelled core marks, together with maximal local S and ordinary rank conditions. Extend to this unrestricted space, then intersect with the finitely many generic rank-open conditions for all k receiver path injections, all d slot ordinary ranks, extra core tangent ranks L, and f0 onto (previously proved). Their common tuple exists by irreducibility. The remaining k-m receivers' path injections are on disjoint slot sets and have their own actual cokernels. The first m maps of the beta stack at this common tuple are precisely the same physical maps identified by the local graph rank condition: all s marks, including the outside ones, have contributed the same shared S, and their projections at the selected vertices have not been replaced. Thus their rank is 2m. Set lambda on remaining receivers to zero (or arbitrary values, which cannot lower the rank of this unchanged row substack).

Consequently the true star portal rank is >=2 floor(k/10) on a nonempty generic open and the affine full tangent rank bound stated in Section 1 follows. This is a partial uniform ordinary geometric theorem: joint rank has increased linearly with k, rather than merely proving isolated maps onto. It does not establish injectivity on the entire K0 of dimension 2k-1. A new construction reaching the rest of the receiver stack, including its C′ kernel directions, is still required. The finite k=2 and k=3 exact all-rank witnesses are separate.

