# Dependent marked frames in width three: an exact local theorem and an uneven P8 allocation

Rectangular H3, `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`. Partial paper proof over C. No Lean verification, submission or claim of all-format coverage. Research base 963f760c933b100ebaf400fa05ec6a0b26e84ac1. The benchmark is the [uneven family](../all-axis-budget-and-uneven-benchmark/PROOF.md); the local theorem below does not require independent marks on both axes. The [previous width-three theorem](../../2026-12-14/optimal-three-slice-blocks/PROOF.md) already handles at most a marks in this orientation.

## 1. The local statement

Let a≥4, n=a+1, b≥n. In dimensions a by b by 3, n full affine Segre tangents together with T additional third-axis arms span the whole tensor space for generic factors if and only if

    3T ≥ 3ab − n(a+b+1).

Necessity is dimension counting. For sufficiency choose X of dimension a, Y of dimension b and H of dimension 3, the dual of the third axis. A conormal tensor is a list of linear maps G_i:X→H indexed by the b coordinate columns of Y. Choose the n middle factors to be the first n coordinate vectors. Choose the first factors x_i as a projective frame in X (any a independent), and the third factors λ_i in H* full spark (any 3 independent). These choices exist, for example a basis plus its sum for X and distinct degree-two moment-curve vectors in H*. Rescaling any x_i is harmless. Thus any column G must satisfy

    λ_j G(x_j)=0 for 1≤j≤n.

For a marked column F at i, also F(x_i)=0 and λ_i F identically zero. These are exactly the annihilation equations from the full tangents. An extra arm imposes the three scalar entries of Σ_i y_i G_i(X_0)=0 for one vector X_0∈X and one coefficient vector y∈Y. All tests below have this form.

The space of an unmarked column has dimension 2a−1: using a frame basis, each vector lies in its own plane, and the final frame relation imposes one nontrivial scalar condition. A marked column at i has dimension a−2: the x_j for j≠i give a basis, and each F(x_j) belongs to the line ker λ_i ∩ ker λ_j. The condition F(x_i)=0 removes two independent scalars, since x_i has all its coordinates nonzero and any two of these lines are independent in the plane ker λ_i.

## 2. Pair one marked column with one unmarked column

For a marked F at i and an unmarked G, order the a basis vectors x_j with j≠i along a path. For each edge l choose X_l supported with nonzero coefficients on its two endpoints. Make these a−1 vectors independent modulo C x_i. Indeed the choice with coefficient 1 on the first endpoint and 0 on the second gives the first a−1 basis vectors, independent modulo x_i, and the nonzero determinant persists with all edge coefficients nonzero. Use a−1 genuine extra arms

    θ_l F(X_l)+G(X_l)=0,

with pairwise distinct θ_l. Apply λ_i; since λ_i G(x_i)=0 and the X_l span modulo x_i, one gets λ_i G=0. For all j≠i write F(x_j)=f_j w_j, G(x_j)=g_j w_j for a nonzero w_j in ker λ_i ∩ ker λ_j. Each edge gives g_j+θ_l f_j=0 separately at its two ends because the corresponding w_j are independent. Thus interior f_j,g_j vanish. Finally F(x_i)=0 kills the endpoint coefficients f_j, by the same independence and nonzero frame coordinates. Then G=0 also. The cost is exactly ((a−2)+(2a−1))/3. If b≥2n one may pair every marked column; §4 removes that padding.

## 3. Unmarked columns at the exact joint budget

For any batch consisting only of unmarked columns, write B for its count. Normalize the frame to x_1,…,x_a a basis, x_*=Σ x_i the final vector, by individual rescalings. Set λ_*=λ_n. Partition the a basis indices into triples and one residual set of g=2,3 or 4 indices congruent to a modulo 3. On every full triple in each column take two tests with scalar kernel spanned by (1,1,1) on that triple. The three values become equal and hence vanish by full spark. Only the g rows now remain, with their individual planes and the constraint λ_* of their sum equal to zero. They have dimension 2g−1 in each column.

* g=2. One weighted test with coefficients 1,2 forces proportional values on their two planes, and λ_* of the sum then forces both to vanish.
* g=4. Group columns into batches of at most three. Use a different surviving pair (1,2), (1,3), (2,3) in each column of a batch. In each column impose the sum on its selected pair and a weighted sum with coefficients 1,2 on the complementary pair. The λ_* condition kills the complementary pair, leaving opposite vectors on the surviving pair. The three possible intersection lines are independent by full spark of λ_1,λ_2,λ_3. One mixed test adding the columns with the same X_0 having distinct first three coordinates kills all remaining values. This costs 2B+ceil(B/3)=ceil(7B/3).
* g=3. Choose dual coordinates so that the three row functionals equal coordinate projections up to individual scalings and λ_* is their sum in the normalized coordinates (all three coefficients are nonzero). In a batch of three columns labelled k=1,2,3 use one test at x_i+x_j in column k for each cyclic (i,j,k). Writing e_l for coordinates of H, the column has values a_k e_k, −a_k e_k, b_k(e_i−e_j) on rows i,j,k respectively. Use two more tests with a common X_0 having pairwise distinct nonzero coordinates u_1,u_2,u_3, mixing the columns by weights (1,1,1) and (q_1,q_2,q_3) with distinct q_l. At each output l subtract q_l times the first test from the second to eliminate the a variables. The remaining matrix on b has zero diagonal; after dividing each column k by u_k its (l,k) entry is the cyclic skew sign times q_k−q_l. It is thus symmetric with nonzero off-diagonal entries and determinant twice their product. All b vanish, and the first test then kills all a since the u_i are distinct. This costs five tests per triple of columns. For one or two leftover columns, two tests per column with scalar kernel (1,1,1) suffice as above. The total is ceil(5B/3).

Including the initial row triples, the cost on unmarked columns is ceil((2a−1)B/3). For b≥2n, using §2 for every mark gives the total

    n(a−1)+ceil((2a−1)(b−2n)/3) = ceil((3ab−n(a+b+1))/3).

All tests use actual product evaluations. The construction proves nonvanishing of a maximal minor, hence generic full span. The local proof uses no arithmetic search.

## 4. Marked-only batches remove the long-axis padding

In fact **b≥n is enough**. For any h₀≥3 marked columns we can kill them in exactly T₀=ceil(h₀D/3) extra arms, where D=a−2≥2. Assign p_i≤floor(D/2) primary probes to each such column with Σ_i p_i=T₀. This is possible because h₀ floor(D/2)≥ceil(h₀D/3). Assign s_i=D−2p_i secondary probes to column i, with a primary probe of i forbidden to act as its own secondary. The sum of demands is h₀D−2T₀≤T₀, and s_i≤T₀−p_i holds since T₀≥D. These are precisely the Hall conditions: the union of the eligible slots for any at least two distinct receiver columns is all T₀ slots, and for a single column it omits only the slots bearing that column. Thus there is an assignment, leaving some probes without a secondary if needed.

For a probe primary i and secondary j, place the actual factors X₀ and e_i+εe_j. Project the vector equation to two coordinates on ker λ_i and its λ_i coordinate. Divide only the latter row by ε (λ_i F_i=0 identically). In the limit the two primary equations read F_i(X₀)=0 in its plane, and the secondary reads λ_i F_j(X₀)=0. With no secondary omit the last equation. For a given column i its own 2p_i primary equations have maximal rank for generic chosen X₀: specialize the probes to sums of disjoint pairs among the a basis vectors x_l, l≠i. Their two line values are independent for each pair. At least two unassigned frame coordinates remain, whose independent lines solve the constraint F_i(x_i)=0 with both coefficients nonzero. This proves the primary rank. If j≠i, the map F_i↦λ_j F_i as a functional on X is injective: every row value except possibly the one at x_j vanishes by full spark if λ_j F_i is zero, and the frame relation kills that last row too. Thus a generic X₀ at each secondary probe kills one dimension of any remaining subspace. For one column its primary and secondary X₀ variables are distinct, so its nonempty minor-open holds. All such opens intersect in the same set of actual X₀ variables, even though a single probe uses a common X₀ for two columns. The ε=0 limiting matrix is injective; hence for generic nonzero ε so is the system of genuine arms. No independent choice of scalar equations inside an arm is used.

For the overall budget let m=b−n. When m≥2 pair p=n mod 3 marked and unmarked columns by §2. Then n−p≥3 marked columns remain, and their total dimension is divisible by 3. Kill them by the preceding marked-only construction, and apply the unmarked construction of §3 to the other m−p unmarked columns. If m=1, pair that one column and apply the marked-only construction to the other n−1≥4; if m=0 apply it to all n. In every case the only rounding is at the end, for exactly ceil((3ab−n(a+b+1))/3) genuine arms. As in §1, maximal minors establish generic rank. The spanning result alone does not assert maximal rank at every smaller T; we claim only the spanning threshold.

## 5. P8: gluing and global consequences

For strict H3 write L=a+b−2, r=ceil(abc/(L+c)), E=ab−r. Suppose 3 divides c, b≥a+1, and

    3E ≤ (a+1)L,    (a+1)c ≤ 3r.

Take c/3 width-three blocks with a+1 distinct labels each. Other labels furnish r−(a+1) extra third arms per block, which suffice by the first inequality. Place surplus labels arbitrarily in blocks. For each block the full-rank condition holds on a nonempty open in the same irreducible parameter space of block-supported factors; variables of other labels on the first two axes are freely generic for that single block. All the finitely many opens intersect. First and second variations can be taken inside each label's block, and third variations in all blocks independently. This gives the actual H3 Jacobian. A maximal minor of degree at most 2abc is nonzero; iterated univariate interpolation on {0,…,2abc} gives the fixed factors before quantifying over all tensors.

In particular, **every strict perfect H3 with r/c=(a+1)/3** is covered. If 3 divides a+1, use the [all-axis divisibility corollary](../all-axis-budget-and-uneven-benchmark/PROOF.md). Otherwise c=3ab/(a+1)−L forces a+1 to divide b and c>b forces b>a+1 (multiply by a+1 and cancel a−2). Hence b≥2(a+1), and 3 divides c by integrality of r. Both inequalities above hold with equality.

For the previous uneven benchmark a=t, b=(t+1)^2, c=2t²+1, t≡1 mod 3, t≥4, one has r=(t+1)c/3, c divisible by 3 and b−2(t+1)=t²−1 a nonnegative multiple of 3. Thus c/3 exact blocks solve the entire benchmark even though all three ratios r/a,r/b,r/c are nonintegral. Each block uses one more mark than the shorter transverse dimension; the frame, rather than an independent assignment, supplies that mark. This does not prove feasibility for arbitrary ratios or solve H3 in full.
