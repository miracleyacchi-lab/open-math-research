# Matrix-pencil base: true off-diagonal-cell transfer and many-low stars without a section-width gate

Status 2026-12-30 JST: self-contained mathematical proof candidate for independent audit. It uses the ACTUAL three-factor base (2,a,b), not a fictitious fused factor. This proves mixed-rank cases beyond the high-k one-hyperplane gate; it does not assert arbitrary all remainders.

## 1. Notation and precise local theorem

Let V=U⊗A⊗B over C, dim U=2, dim A=a, dim B=b, N=2ab, S=a+b−1. There are p generic actual independent pure radial marks, q=N−p=kS+σ, 0<σ<S. A chosen last-axis occupancy has one high group of h=k+v active owners (v≥1) and b0 low groups of k owners each. Distinct groups have disjoint actual owner labels. The high relation dimension is κ=vS−σ>0. Assume
  h≤min(a,b),  p−κ≥h+b0 k.
In particular the high plus all non-high penultimate radial count equals N−hS; the penultimate list of h+b0 k labels can be extended by p−κ−h−b0 k additional actual radial labels. Final κ labels are distinct from every designated high or low owner (they may be active in some other last-axis group). Every original actual pure mark remains part of the full radial tuple.

Choose integers R,C≥1 with R+C≤h, write a'=a−R,b'=b−C, and assume
  k≤min(a',b'),
  k(a'+b')+h−R−C ≤ 2a'b',
  k+1≤2min(a',b').
Choose pairwise disjoint nonempty subsets C_l of a set of C column indices (l=1,...,b0) for those low groups to receive nonzero transfer. For every such group let m_l≤min(σ,R|C_l|) be its number of assigned edge columns, and let M=sum_l m_l≤κ. Unassigned low groups may simply be omitted from b0 and counted among other radial labels. Assume κ≤RC. Then there is a genuine last-coordinate first-order transfer of rank at least M from the true κ-dimensional high kernel to the direct sum of the indicated σ-dimensional low cokernels. In particular:
* If M=κ, this star is column full.
* If M=b0 σ, it is row full.
No condition κ≤k, k≥S, p>min(a,b)+..., or hypersurface factoriality is used.

Equivalent easy cut-packing sufficient condition: choose R,C satisfying the above conditions and
  sum_{l:m_l>0} ceil(m_l/R) ≤ C,   κ≤RC.
Take each C_l of the indicated size, then choose m_l distinct cells in its R×C_l rectangle, and choose the remaining κ−M distinct cells anywhere in the unused R×C rectangle. We only use one direction of ordered cell (row in R, column in C); no doubling from a reversed cell is assumed.

## 2. Actual high diagonal tangent decomposition

Take high marks u_i⊗e_i⊗f_i, i=1,...,h, with h binary lines [u_i] distinct. A basis of actual affine tangent directions shows that the high tangent sum T_H is an internal direct sum of the h individual affine tangents, dimension h(a+b)=h(S+1). Indeed in cell (i,i), the own U variation is two-dimensional; in an off-diagonal (i,j) with both high indices, there are exactly two independent lines u_i and u_j from the respective B- and A-direction arms; in a cell with exactly one high row/column there is one line; all others zero. Each high mark's radial is contained only in its own diagonal cell. Modulo their radial span R_H the h reduced spaces are direct, dimension S each.

Choose disjoint index subsets I_R,I_C⊂{1,...,h} of sizes R,C. For every one of the κ selected distinct directed cells e=(i,j) in I_R×I_C, choose the actual pure x_e=(u_i+u_j)⊗e_i⊗f_j (the displayed nonzero vector is literal; independent lines). For cells assigned to low l, also retain the actual pure companion y_e=u_j⊗e_i⊗f_j (one may instead use u_i). In each paired cell x_e,y_e are independent. Let E_l be the span of all κ x_e and the m_l companions assigned to low l. Its dimension κ+m_l≤vS since m_l≤σ. All E_l lie in the corresponding off-diagonal rectangle and are disjoint from R_H. The final κ pure radials will be exactly the x_e.

## 3. Actual low rank and independence of its E_l: separate nonempty open

For each designated low group we need
 T_L + R_H + E_l
to be a direct sum, where T_L is the sum of its k individual true affine tangents. This is a statement about actual marks and an actual fixed E_l formed from high binary lines. To witness it, specialize just that low group's k marks to U⊗A'⊗B', where A' is the coordinate complement of I_R rows, B' the complement of I_C columns. The low tangent sum has support in the direct three ambient blocks
 U⊗A'⊗B', U⊗A_R⊗B', U⊗A'⊗B_C;
it is identically zero on the E_l rectangle U⊗A_R⊗B_C. Its first block consists of the k actual inner affine tangents. These are generically independent when k≤min(a',b'), by the same literal independent-binary-diagonal construction as §2, dimension k(a'+b'). In every external row in A_R, the low tangent projection is the same span of k actual pure products u_i^L⊗w_i^L in U⊗B', of dimension k generically; in every external column in B_C the analogous k pure products u_i^L⊗v_i^L span in U⊗A'. The separate block rank opens are nonempty and meet on the actual irreducible inner low mark product. Total dimension k(a'+b')+Rk+Ck=k(a+b).

The high radix diagonal vectors partition accordingly. For i∈I_R its own column i is NOT in I_C, so it lies in a distinct external row, and it avoids the span of the k generic projected pure products there by k+1≤2b'. For a fixed such pure vector, nonempty openness follows by choosing k generic pure products successively outside the span of that vector and earlier products; those actual products span the full ambient. Similarly the high radix diagonal vectors with i∈I_C lie in distinct external columns and avoid the k generic pure products by k+1≤2a'.

The remaining h−R−C high radix vectors lie in the inner block. They have independent A' and B' coordinate projections, since their original distinct diagonal indices lie outside both I_R and I_C. Start instead with generic such high pure radial vectors and generic k low inner marks. By the inner tangent independence, and the spanning property of actual pure vectors, the high pure radial additions are successively independent of the low tangent span, by the stated room k(a'+b')+h−R−C≤2a'b'. Generic high A',B' projections are independent (their count≤min(a',b')), so use GL(A')×GL(B') to send them to the indicated fixed distinct diagonal coordinates. Thus for a nonempty open of choices of their binary lines, and some actual low inner tuple, the required inner directness holds at the fixed high coordinate diagonals. More explicitly, the nonvanishing rank condition on binary high lines × actual inner low marks is a nonempty generic open; its projection contains a nonempty open (it is dominant and projection is open). All binary high lines can be chosen once generically and pairwise distinct so this holds. The external row/column avoidance conditions above are nonempty opens on the same inner low-mark product for every fixed such high binary tuple. Their intersection is nonempty. Hence the total direct sum T_L+R_H+E_l is actually witnessed. No need for low coordinate row and column occupancies to be disjoint inside the high index set; that overly restrictive condition is removed.

Although we specialized one low group for this rank witness, its nonzero minor holds on a nonempty open of the unrestricted actual low-mark parameter space at the fixed high diagonal + binary tuple. The same reasoning works separately for every low l. All high binary lines, all fixed x_e and y_e, and all high diagonals remain the same for all these nonempty open conditions.

## 4. Penultimate common physical marks and quotient

There are p−κ high + non-high penultimate radial labels. Fix high radials and final κ pure radials x_e as above. All other p−κ−h marks are free actual pure points, including all k b0 designated low owners. As they are generic, their images in V/T_H are independent and fill that complement, whose dimension
  N−h(S+1)=p−κ−h
is exactly their number; this is the spanning property of the actual Segre, a separate nonempty open. Consequently the penultimate quotient W=V/R_pen by all p−κ radial vectors has dimension hS, with the high reduced tangent spaces forming a direct decomposition W=⊕ A_i. The pure radial vectors in R_pen are themselves independent by this rank condition.

For a designated low l, after choosing its low witnesses as §3, every remaining non-high penultimate radial has no tangent condition in THIS local test, although it may be an actual owner in a different test. Add these pure radials successively, generically independent of T_L+R_H+E_l and earlier such radials. Their number is p−κ−h−k, and total dimension of this enlarged span is
  k(S+1)+h+(κ+m_l)+(p−κ−h−k)
    = kS+p+m_l = N−σ+m_l ≤ N.
Thus the desired rank condition is a nonempty open of the product of ALL free penultimate actual pure marks for this low group. Intersect all the finitely many such opens and the high-complement open in this same irreducible parameter product. They do not require simultaneous coordinate specialized low positions; the rank minor each separately exhibits is nonzero on the common actual parameter product.

In W the low reduced span C_l has dimension kS, and the images of the κ x_e plus its m_l selected companions remain independent modulo C_l. In particular the images of all x_e are independent in W. Quotient them finally, Q=W/K with K=span{x_e}, dim κ; the actual p radial marks are independent. The true high kernel is identified with K through the high direct decomposition of W. Its sum fills Q; the true low sum injects into Q and its cokernel has dimension σ. The m_l companions remain independent in this true low cokernel, by the exhibited E_l rank. All of these are exact rank statements for actual marks. We have not assumed abstract generic quotient spaces.

## 5. Exact transfer with cut-supported last-coordinate motions

Specialize the high and low last vectors to their own basis directions. For each low l independently vary the last-coordinate component of every high owner i in the l direction with scalar λ_{li}; all radial fibers remain fixed. On a high relation x_e=(u_i+u_j)⊗e_i⊗f_j, its two true high components are the two pure arm vectors u_i⊗e_i⊗f_j and u_j⊗e_i⊗f_j because the high direct decomposition remained a direct sum after the penultimate quotient. There are no other components, and the sum x_e is killed in Q. The physical first-order transfer into low l is
  (λ_{lj}−λ_{li}) y_e mod (C_l+K)
when using the companion on the j arm. Set λ_{li}=0 for all high row endpoints i∈I_R; set λ_{lj}=1 for j∈C_l, and 0 for all other high column endpoints. This is permitted independently for each l. Then every designated edge column assigned to l maps to its actual companion in that low cokernel and to zero in all other designated low cokernels. The latter holds exactly because its column endpoint belongs to no other C_l. Companions for m_l selected columns are independent by §4. Unassigned relation columns are irrelevant for a row-full selected minor; all are assigned for column-full.

Thus the direct selected columns have rank M. First-order Schur-complement transfer at a true basis last-vector specialization gives rank gain M on a nonzero parameter, with all last vectors nonzero. This uses ordinary constant-rank pivot elimination: the leading term of an M×M minor in the initial kernel-to-cokernel Schur block is ε^M times the nonzero selected transfer minor. No independently-variable entries inside a matrix block were assumed.

The resulting rank property is a nonempty open on the unrestricted actual full p-mark tuple for the designated labels: our constructed full tuple lies in the expected basis-grouping high/low rank charts, and the relevant rank minor is rational there. This open allows simultaneous independent stars on disjoint high/low owner slots in one generic actual base tuple, by intersecting their finitely many permutation opens. For each star its own final κ pure labels and coordinate specialization may differ; the open condition transferred to the unrestricted common tuple does not impose those special positions. Distinct stars use independent physical last-motion blocks.

## 6. Consequences and exact unresolved scope

One-edge all-signs: take v=1 and a single low, m=min(κ,σ), choose R,C with RC≥κ≤S and k≤min(a−R,b−C), inner room as above. There is always enough capacity if R,C≈sqrt(S) and the original margins a−k,b−k,h are each ≫sqrt(S), with h+b0k≤p−κ. The transfer is exactly min(κ,σ). These gates hold for comparable three macroscopic dimensions with one binary factor if the largest macroscopic dimension is used as the last factor, and scaling sufficiently large, because k≈2ab/(a+b+d) is a strict fixed fraction below min(a,b), p≈kd≫S, and N−h(S+1)≫k. No requirement three sets of actual full base tangents be independent. This is distinct from the earlier triple-intersection and universal hyperplane proofs.

For many lows: let q=kS+σ, occupancy A=kd+H, 0<H<d. Replace ordinary size k+1 high groups by groups of excess v≥1, size k+v, so their excess over k sums to H. Remaining last slots have k owners. Each high has true kernel κ_v=vS−σ. Use the theorem to map selected relation columns to its assigned distinct lows. If a partition into such disjoint stars satisfies per-star actual geometry and packing plus the following counts, it obtains the full expected global mixed rank:
 column sign: all high κ_v columns assigned to lows with per-low m_l≤σ;
 row sign: each low assigned σ columns from one high, and no high uses more than κ_v.
 
For example g=gcd(S,σ), v*=σ/g. Group actual H excess owners into full excess v* groups and at most one remainder v in [1,v*−1]. A full group has κ_v/σ=S/g−1 integer low capacity. For column sign HS≤dσ, the required count of all high plus low slots equals ceil(HS/σ)≤d using ceil(κ_v/σ) per group, so spare lows may be unused. Row sign HS≥dσ instead gives sufficient total floor(κ_v/σ) low capacity for all last slots, since floor(HS/σ)≥d. In BOTH cases every actually used star must satisfy the separate geometry/count gates of §1, including enough remaining radial labels outside its owner groups. This is a genuine sufficient arithmetic construction, not an automatic arbitrary-residue theorem. In primitive residue and near-perfect situations, v* and required low groups may be too large for the high inner matrix pencil or for p−κ≥h+b0 k; no extrapolation.

The cut-support proof permits larger κ_v than k, limited by RC and the available rows/columns rather than scalar evaluation rank κ_v≤k. Nevertheless when many high groups must transfer into one common low, disjoint high→low star packing can fail. No joint overlapping-star rank is inferred from separate nonempty pairwise minors. A high-to-many-low star is what is proved here, not its converse. The direct split using the binary axis as last d=2 has p=2k+1 and no spare pure labels; its odd nearcritical case is not covered by this proof. No global AOP claim.
