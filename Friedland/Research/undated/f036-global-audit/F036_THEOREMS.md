# F-036-global — Complement-rectangle perturbation at the exact generic-rank bound

2026-12-02 JST. Mathematical proof over Q/C; finite exact arithmetic regressions. **Restricted global families, not the full Friedland conjecture. No Lean kernel acceptance.** This extends F-035 directly and does not assume F-031/F-034 or any additional local tangent theorem. No claim of literature novelty.

## 1. General disjoint-hole theorem

Let k>=2, A_g,B_g>=2. Partition all row labels into I_g of size A_g and all column labels into J_g of size B_g. Put a=sum A_g, b=sum B_g, S=all cells except I_g x J_g for all g, and r=|S|=ab-sum A_g B_g. Each occupied cell t=(u,v) corresponds to one rank-one point. Choose rational vectors z_t in Q^c in general linear position, for example (1,lambda_t,...,lambda_t^(c-1)) with distinct integer lambda_t. Whenever c<=r, any c distinct labels span Q^c.

For every hole g, choose arbitrary maps F_g:outside rows -> Z/A_g and G_g:outside columns -> Z/B_g. Identify I_g and J_g with these cyclic index sets. For a hole cell (i,j) in local indices, write U_g(i) for the outside rows mapped to i and V_g(j) for the outside columns mapped to j. Let d_u and e_v be the degrees of S. Set m_g(i,j)=|S intersect (U_g(i) x V_g(j))|. Define the integer

N_g(i,j)=a+b-A_g-B_g + sum_(u in U_g(i))(d_u-1) + sum_(v in V_g(j))(e_v-1) - m_g(i,j) + m_g(i-1,j-1).

**Theorem.** If 1<=c<=min_(g,i,j) N_g(i,j), then some r genuine rank-one tangent spaces span C^a tensor C^b tensor C^c. In particular grank<=r. The c<=r condition follows automatically from the label-count proof below. If r=ceil(abc/(a+b+c-2)), this gives equality.

### Proof: original tangent equations

At the occupied cell t=(u,v), choose x_t=e_u+epsilon p_t(delta), y_t=f_v+epsilon q_t(delta). Both p_t and q_t consist of contributions in all groups. For each g for which u is outside I_g, put i=F_g(u) and prescribe the component in I_g to be

p_t^g=lambda_t e_i + delta * U_t^g e_(i+1) if v is in J_g,
p_t^g=lambda_t e_i otherwise.

Put p_t^g=0 if u is in I_g. For each g for which v is outside J_g, put j=G_g(v) and prescribe

q_t^g=lambda_t f_j + delta * V_t^g f_(j+1) if u is in I_g,
q_t^g=lambda_t f_j otherwise.

Put q_t^g=0 if v is in J_g. All indices inside each group are cyclic. U_t^g,V_t^g are freely chosen rational coefficients, and the lambda_t are distinct. No additional rank-one terms are used.

A dual trilinear form H annihilating the actual tangent must satisfy H(x_t,y_t,-)=0, H(x_t,-,z_t)=0, H(-,y_t,z_t)=0. If the Jacobian were nonsurjective over C(epsilon), clear denominators and divide out the common epsilon power of a nonzero polynomial annihilator. Its constant term H0 is nonzero. At epsilon=0 the occupied cells of H0 vanish identically; its hole-cell covector L_(i,j) annihilates the labels of all occupied cells incident to its row or column.

For distinct occupied s=(u,v), t=(u,v') in the same row, subtract H(x_s,y_s,z_t)=0 from H(x_t,y_s,z_t)=0, divide by epsilon, and set epsilon=0. This gives exactly sum_l (p_t[l]-p_s[l]) H0(e_l,f_v,z_t)=0. If v is in J_g, only rows l in I_g remain. The transposed formula for s,t in the same column is sum_j (q_t[j]-q_s[j]) H0(e_u,f_j,z_t)=0. Since each row and column lies in just one group, the first-order equations with target in a given hole involve **only** that hole. All coefficient choices come from one common set of p_t,q_t; distinct target-group coordinates are independent.

### A second parameter removes the repeated evaluations

It suffices to show that the first-order equations together with the initial incident-label constraints have no nonzero kernel over C(delta). Suppose otherwise, clear denominators and divide out the common delta power. We get a nonzero leading array L^0 at delta=0. At delta=0 all nonzero coefficient differences are (lambda_t-lambda_s) times a single coordinate basis vector. For a cell (i,j) of hole g, this forces L^0 to annihilate the following label sets:

1. all labels incident to the cell's row or column (a+b-A_g-B_g distinct labels);
2. all marks in an outside row u with F_g(u)=i, except the mark in column j of the hole (sum(d_u-1) labels);
3. all marks in an outside column v with G_g(v)=j, except the mark in row i of the hole (sum(e_v-1) labels).

The incident set is disjoint from 2 and 3, and their intersection has exactly m_g(i,j) labels. These facts follow from S being precisely the complement of disjoint complete rectangles.

Take any outside-outside occupied mark t=(u,v), with i=F_g(u), j=G_g(v). The four marks s=(u,j), s'=(u,j+1), w=(i,v), w'=(i+1,v) are all occupied (here i,j denote the physical labels in the hole). Dividing first-order equations by nonzero lambda differences yields four equations for evaluation at the SAME z_t:

L_ij(z_t)+delta alpha L_(i+1,j)(z_t)=0,
L_ij(z_t)+delta beta L_(i,j+1)(z_t)=0,
L_(i,j+1)(z_t)+delta alpha' L_(i+1,j+1)(z_t)=0,
L_(i+1,j)(z_t)+delta beta' L_(i+1,j+1)(z_t)=0,

where alpha=-U_s^g/(lambda_t-lambda_s), alpha'=-U_s'^g/(lambda_t-lambda_s'), beta=-V_w^g/(lambda_t-lambda_w), beta'=-V_w'^g/(lambda_t-lambda_w'). Since A_g,B_g>=2, the two U variables and two V variables are distinct. The rational polynomial alpha*beta'-beta*alpha' is not identically zero: its two monomials are different. Take the product over all g and outside-outside t, after clearing the nonzero integer denominators. The polynomial ring over Q is an integral domain; there is one common rational choice of all U,V on which the product is nonzero. This remains true if the product is empty.

Eliminating the first three cell evaluations in the four equations gives delta^2(alpha*beta'-beta*alpha') L_(i+1,j+1)(z_t)=0. Thus this extra cell evaluation is identically zero over C(delta), and also vanishes for L^0. For each target cell (i,j), there are exactly m_g(i-1,j-1) such additional labels, disjoint from the preceding three sets (both cyclic indices changed, and both source axes outside the hole).

In total L^0_(i,j) vanishes on N_g(i,j) DISTINCT labels. This proves N_g(i,j)<=r, and our assumed c bound forces each L^0_(i,j)=0 by Vandermonde independence. This contradicts its nonzero leading coefficient. Hence the entire first-order map is injective over C(delta). A nonzero maximal minor with rational coefficients permits a common nonzero rational delta. At this choice, the preceding epsilon-leading-coefficient argument forces the original tangent annihilator to vanish over C(epsilon). Choose a nonzero rational epsilon at a nonzero maximal minor. The original three-factor Jacobian is surjective. By the parameter-count lower bound, equality follows at expected r. QED.

## 2. Uniform rectangles, exact perfect formats

Take all A_g=A>=2 and B_g=B>=2 and k>=2 groups. Use the identity local-index maps from every outside group. Then every overlap count is (k-1)(k-2) and each N_g(i,j) is (k-1)(k(A+B)-2). Thus for a=kA,b=kB,r=k(k-1)AB we have full tangent span for all 1<=c<=(k-1)(k(A+B)-2). At equality r(a+b+c-2)=abc. This includes (6,6,20), (6,9,26), (8,8,42). The delta=0 residual loses exactly (k-1)(k-2) dimensions PER hole cell at the equality width; the four-equation second-parameter correction removes them.

## 3. General balanced multiplicities, nonuniform sizes

Let there be finitely many distinct types (A,B), each of both dimensions >=2, with positive multiplicities t_(A,B). Suppose for every pair of DISTINCT types g,h, A_g B_g divides t_h. For a fixed target hole of type (A,B), map each other hole of the SAME type bijectively in both local axes. For every DIFFERENT source type (U,V), index its copies in batches of A B and assign each shift pair (alpha,beta) in Z/A x Z/B once. Map its source row i to (alpha+i) mod A and source col j to (beta+j) mod B.

For all copies of a given other type, the number of rows mapped to i is t_h U/A, the number of cols mapped to j is t_h V/B, and the sum over source copies of the product of these per-copy counts equals t_h U V/(AB). All three are independent of i,j. For copies of the same type each map is a bijection. Since each source row degree d_u=b-B_h and source col degree e_v=a-A_h depends only on the type, the weighted row/column sums in N_g are constant across local indices. The overlap m_g is the number of pairs of outside assigned rows/cols minus pairs lying in the same other hole; the two preceding uniform-count facts make it constant too. Thus the overlap correction in N_g cancels numerically (but is essential to recover the actual missing evaluations), and

N_g = a+b-A-B + (r-A(b-B)-(a-A))/A + (r-B(a-A)-(b-B))/B
    = 2+(r-a)/A+(r-b)/B.

In particular the last expression is an integer under the assumptions. Theorem 1 gives global full tangent rank for 1<=c<=min_g N_g, without any local existence assumptions. The hole-specific upper capacity for the first-order approach is also necessary: the number E_g of available first-order equations in hole g equals B*(r-A(b-B)-(a-A)) + A*(r-B(a-A)-(b-B)). The initial residual is AB*max(0,c-(a+b-A-B)). If c>N_g and positive residual, E_g<D_g, so the first-order equations cannot suffice for this particular disjoint-hole support, regardless of coefficient choice. This is NOT a limitation on the original tensor problem or on higher-order terms.

Weighted average identity: sum_g A_g B_g N_g = r(a+b-2). Therefore the dimension-count equality width is the area-weighted average of the hole capacities. At a perfect format all of them must agree for this particular first-order disjoint-hole approach.

### 3a. Arbitrarily large nonuniform square-ended perfect family

Choose any A,B>=2 and t>=1 with AB|t. Use t copies of (A,B) and t copies of (B,A), merging the types if A=B. Put N=t(A+B), R=N^2-2tAB and C=(t(A+B)^2/(AB)-2)*(N-1). Every capacity equals C. Thus grank(N,N,C)=R by the exact perfect equality R(2N+C-2)=N^2 C. Since AB>=A+B for A,B>=2, C<=(N-1)^2 and C>=N. This proof works even when the hole dimensions differ. No claim that these cases were previously unknown mathematically.

### 3b. Strictly rectangular first two axes, rank-sharp nonperfect family

For every integer t>=1 use 6t holes of type (2,3) and 6t+6 holes of type (3,2), so both multiplicities are divisible by 6. Before sorting the axes, a=30t+18, b=30t+12, and r=900t^2+828t+180. The two capacities are c=750t^2+665t+139 and c+1 respectively. The global bound applies at c. Its dimension-count slack r(a+b+c-2)-abc=36t+36 satisfies 0<=slack<a+b+c-2=750t^2+725t+167, so r is exactly the expected rank. Also (a-1)(b-1)-c=150t^2+175t+48>0 and c>=max(a,b). After sorting this proves

    grank(30t+12,30t+18,750t^2+665t+139)=900t^2+828t+180.

The first two dimensions have gcd 6, whereas ab/(ab-r)>6, so no uniform complement-rectangle construction on these two axes has the necessary term count. The prior diagonal construction on those axes also cannot attain r>ab/2. This only establishes escape from those specific constructions in this orientation, not novelty relative to every other method or literature.

## 4. Actual finite verification (not used for the proof)

Commands in this directory (NumPy 2.3.5, Numba 0.65.1):

    python friedland_F036_complement_global.py
    python friedland_F036_nonuniform_holes.py
    python friedland_F036_failed_support_audit.py

Uniform complement: 10 residual tests (including 2 repeats at GF1013); exact structural label set counts, coefficient cross-product tests, mod-p elimination. Original full Jacobian at GF1009: 4x4x6 rank96/96, 6x6x20 rank720/720, 6x9x26 rank1404/1404, 8x8x42 rank2688/2688. All epsilon=delta=1 in these four examples. Larger residual-only tests up to 12x12x110 (all holes full); GF1013 repeats for 6x6x20 and 8x8x42. Independent reverse-pivot RREF ranks agree for residual size <=300. Some larger cases needed a second/third coefficient choice (not fixed-coefficient universal claim).

Nonuniform: two holes (2,4) and two holes (4,2), using shorter-direction paired cyclic shifts. 12x12x77, r=112, four exact 472x472 residual matrices, all rank472 at GF1009; independent reverse-order RREF agrees. This is a genuine first-order certificate plus the proved epsilon argument, not a directly computed 11088-row original Jacobian. The strict rectangular family was checked with explicit maps and integer arithmetic at t=1,2,3,5,10 (no huge Jacobians were computed). The t=1 and t=2+ counts are formula regression tests, not independent numerical rank certificates.

Failures preserved: previous 5x15x35 and 6x18x49 were tested in all three axis orientations, with both Vandermonde z and independently chosen random z subject to initial general-position rank conditions. At the two original orientations the best tested residual ranks remain 495/545 and 1026/1071. Other orientations also failed. One randomly sampled initial z configuration was singular and was rejected before testing. These experiments do not prove that every support or every first-order construction fails, nor that these formats are defective. They motivate moving beyond the restricted disjoint-hole geometry.

## 5. Remaining global problem

The theorem proves broad unrestricted-parameter families, but its missing-cell support must decompose into disjoint complete rectangles with suitable capacities. Arbitrary expected ranks need not admit such a support. In particular, if a=5 and all hole heights are >=2, then the missing area is at least 2b and r<=3b; hence (5,15,35) with r=50 cannot be reached by this theorem. The other orientations are not claimed impossible in general. A global construction with overlapping holes, or a new direct rank argument beyond first-order support perturbations, is still needed. The specific general Friedland assertion remains open in FormalConjectures; no Lean/lake executable in this environment, no new formal acceptance. Do not submit this as a proof of the original conjecture.

Source: Friedland, On the generic and typical ranks of 3-tensors, LAA 436 (2012) 478–497, arXiv:0805.3777; FormalConjectures.Arxiv.«0805.3777».TensorRank; F035_GLOBAL_DIAGONAL_PERTURBATION_20261202.md.
