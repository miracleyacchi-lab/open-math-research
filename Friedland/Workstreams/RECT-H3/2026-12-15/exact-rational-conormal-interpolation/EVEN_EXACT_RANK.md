# Sharp even-output interpolation from projected products and vertex nullspaces

Paper-level result for RECT-H3 over C, not a proof of all H3. It concerns generic output factors, not the prescribed factors of a particular donor network. Compare the local setup of [shared-donor-path-pencil](https://github.com/miracleyacchi-lab/open-math-research/blob/0f2f7ac7d648c33323414077eaeeae345749a62d/Friedland/Workstreams/RECT-H3/2026-12-15/shared-donor-path-pencil/PROOF.md), and the core evaluation bounds of [segre-matching-core](https://github.com/miracleyacchi-lab/open-math-research/blob/0f2f7ac7d648c33323414077eaeeae345749a62d/Friedland/Workstreams/RECT-H3/2026-12-15/segre-matching-core/PROOF.md). No H2 reproof or reliance on an open H2/H3 argument.

## Theorem

Let h=2s with s>=5, and h<=K<=min(A,d). In A x d x h take K generic full Segre tangent spaces and T further generic genuine third arms (x tensor z tensor C^h). For every integer T>=0 their span has codimension exactly

    max(0,h*A*d - K*(A+d+h-2) - h*T).

In particular the raw dimension inequality is sufficient, with no rounding loss, no bound on K/h, and no condition on A+d-2K. Below the proof uses h>=10 solely for the residual-core bookkeeping.

Normalize the K marked pairs of first and second factors to coordinate pairs (i,i). Put H=(C^h)^*, and write their third factors as generic lambda_i in H^*. The conormal consists of H-valued matrices G, with G_ii=0 and lambda_i zero on the i-th row and column, for i<=K. Distinct lambdas are nonproportional; its dimension before additional arms is exactly hAd-K(A+d+h-2). Each further arm is one evaluation G(x,z)=0 of h outputs. All ranks below refer to these actual evaluations. It suffices to attain full row rank at the floor of dimension/h and injectivity at the ceiling: deleting or appending evaluations proves all counts.

## Projected products lemma

For a bipartite live-cell graph with N edges and v incident vertices in c connected components, let p(x,z)=(x_i z_j) on the live cells. If 0<=b<=v-c-1, the common kernel of N-b generic evaluations is a generic b-plane in the scalar edge space, in the sense that it meets any prescribed nonempty Zariski open of the Grassmannian.

Indeed p spans the scalar dual by coordinate products. At nonzero coordinates its differential has rank v-c: the nullspace consists of opposite relative changes on the two parts of each component. For N-b generic products, the tangent at each one plus the remaining N-b-1 products spans the whole space, by fixing that one first and applying spanning to the quotient (N-b-1>=N-v+c). These finitely many open conditions coexist with linear independence. Thus the differential of the span map to the Grassmannian is onto: moving a single product permits any image of that basis element modulo the span. Over C the map is dominant, proving the assertion. This argument also works with any nondegenerate parametrization with the stated differential lower bound.

In particular we may design a special scalar kernel in a rank calculation and then invoke openness, even if that particular kernel is not realized by products. If further evaluations are involved use openness jointly in the chosen kernel and the later evaluation parameters, in local basis charts.

## Cross rectangles

Partition the K labels into m=floor(K/s)-1 groups of size s and a final group of size t=K-ms, s<=t<2s. First kill the unmarked corner by independent coordinate evaluations. On every ordered rectangle between different groups one side has size s, the other u>=s. Use su-u evaluations supported just there. The desired scalar kernel is the span of indicators of u disjoint matchings of s edges (assign the s rows to cyclic shifts of s consecutive columns). Each matching contains h different labels, whose lambdas span H^*, so the conormal intersection is zero. The projected products lemma applies since u<=s+u-2. Cost is exact: su*(h-2)=h*(su-u). These evaluations are disjoint by rectangular support.

## Remaining core

The live core consists of all directed off-diagonal cells inside the groups. There are N=ms(s-1)+t(t-1) cells. Put

    b=ceil(N/s),   r0=b*h-2N,   0<=r0<h.

We use N-b further evaluations, leaving r0 dimensions. Under one more generic evaluation this residual will embed in H. The live bipartite graph has 2K vertices and m+1 components, as each group has size >=3. The projected products lemma applies: N/s=m(s-1)+t(t-1)/s<=2K-m-2, since ms+2t-t(t-1)/s>=2. Cross cells are zero already.

**Matching case.** Regard the directed cells as distinct parallel edges of an undirected multigraph. If floor(N/s)>=2t, there is a partition into matchings of s edges and at most one nonempty smaller matching of q=N mod s edges. Indeed the graph is edge-colorable in 2t colors by taking two copies of round-robin factorizations on each group (add a dummy vertex for odd sizes; pair opposite positions with one vertex fixed, rotating all others). If q>0 remove any q-edge matching first, available because the group sizes afford at least s-1 disjoint pairs in total. Color the rest using floor(N/s) colors, allowing empty colors. If sizes differ by >=2, an alternating path between the two colors can transfer one edge from the larger to the smaller. The sum of squares decreases, so eventually all sizes equal s. The indicators of the resulting b matchings give the scalar kernel. Full groups die; the only possible residual is a vector of H killed by the 2q endpoint lambdas on the smaller matching, hence of dimension r0. A generic product on marked coordinates evaluates it injectively.

**Vertex case.** The remaining possibility requires m=1, since for m>=2,
N/s-2t=(m-1)(s-1)-2+(t-s)(t-s-1)/s>=0.
Write D=t-s, K=h+D. Then D(D-1)<2s and

    b=2t-2+k,   k=ceil(D(D-1)/s)<=2.

For a vertex i in a group of size a_i=s or t the incidence degree is d_i=2(a_i-1). Set u_i=b-d_i. Thus u_i=2D+k on s, and k on t. We have 2u_i<=b-2 in both groups: it suffices that 2s-2D-4>=k. For s>=5, (s-2)(s-3)>=2s for s>=7, so then D<=s-3; for s=5,6 direct substitution gives respectively D<=3,3. At s=5,D=3 the sufficient inequality fails; however here N/s=4+56/5=15.2 and t=8 is even. Use the matching proof with 2t-2 colors on the even t group and at most 2s on the smaller group; both are <=floor(N/s). Thus this single pair is excluded from the vertex case.

Choose generic u_i-planes U_i in B=C^b. For each edge e=ij choose a scalar covector w_e in (U_i+U_j)^perp. At every vertex i these covectors span U_i^perp: holding U_i fixed, the allowed subspaces for each distinct neighbor are independent generic (b-2u_i)-planes in U_i^perp. Each supplies two generic vectors (one per directed edge), jointly independent since b-2u_i>=2 and the total is d_i. The nonempty opens for all vertices coexist. The w_e span B^*, since already two distinct U_i in the same group are disjoint. Use as scalar kernel the image of B under these w_e.

An H-valued kernel vector is an element of B tensor H. Contracting by lambda_i gives v_i in B. The edge conditions say exactly v_i in U_i. A D-by-K relation matrix C for the lambda_i has every D columns independent, by the complementary minors identity. The remaining condition is

    sum_i C_i tensor v_i=0,

where C_i is column i. We have sum u_i=Db+r0. For generic U_i the displayed map is onto and this residual embeds via a generic scalar covector on B. To see this, for r0>0 all u_i are positive (k>0); choose D+r0 distinct vertices and give each the last coordinate of B. Distribute the remaining capacities consecutively around the first b-1 coordinates, one vertex at a time. No vertex repeats a coordinate since u_i<=b-1; total D(b-1) gives exactly D labels at each of those coordinates. Use their assigned coordinate planes as U_i. If r0=0 simply do the same cyclic distribution on all b coordinates with D labels per coordinate. Thus each coordinate has full rank D; the kernel is confined to the last coordinate when present. This also covers D=0. The two desired ranks are open conditions and therefore hold for generic U_i and a generic scalar covector. Finally for generic w_e the covector induced by a generic product, sum_e x_i z_j w_e, is generic in B^*: the same live differential has rank >=b and generic linear projection retains rank b. Here the rank conditions already proved hold on a nonempty open in the full space of injective B-to-edge-space matrices together with an arbitrary covector, so generic projection can be used after the construction. This proves the assertion for the core.

## Strips and joint rounding

There remain K maps from an m'=A+d-2K dimensional space into ker lambda_i, coming from marked-unmarked and unmarked-marked cells combined. An evaluation sum_i y_i F_i(v) is realized in a limit: use marked portions epsilon*y in both factors and the two unmarked portions of v. Divide by epsilon; the corner is already zero and core terms are O(epsilon). Thus these evaluations separate from the previous core, while any final evaluations can still be ordinary products.

Split the strip source into h-blocks and one remainder, ignoring zero sizes. For a block of size l<=h write b'=ceil(lK/h). On its l-by-K scalar cells use lK-b' product evaluations. The scalar kernel is generic by the lemma if l>=2 (b'<=K<=l+K-2); if l=1 all scalar evaluations are products. For an explicit kernel take b' products v_j tensor y_j where v_j are full spark in C^l. Assign lK cyclic slots 1,...,K repeated l times to groups of size h with a last shorter group if needed; y_j is the indicator of its group. No label repeats in a group, and each label sees l independent vectors. Therefore the products are independent and the lambda conditions impose exactly the corresponding endpoint equations separately on each H-valued coefficient. Full groups die; only a shorter group of size p may survive, with residual H_1=intersection of ker lambda_i on that group, of dimension r1=h-p; take r1=0 if no shorter group. Only the remainder block can contribute this. A permutation of cyclic slots permits any p-subset of labels in the last group.

After the core construction, choose one generic ordinary evaluation for which the core residual injects with image H_0 of dimension r0. If r1>0, choose the p labels so that their restrictions to H_0 have rank min(p,r0), possible because all lambda_i span H^*. For the explicit strip kernel the same ordinary evaluation maps the last group onto H_1 by a nonzero scalar: this is a nonzero bilinear polynomial in the two factors for each possible last group and generic full-spark vectors; all finitely many choices can be secured before fixing the evaluation. It follows that this evaluation has rank min(h,r0+r1) on the joint residual. If r0+r1>h a second evaluation supported just on marked coordinates kills the remaining kernel, since projection of that kernel onto the core is injective. The same statements with absent residuals are immediate. All conditions are joint open ranks, so the kernel designs may be replaced by actual products, and the separated strip limits by nonzero epsilon. Thus the total floor and ceiling counts attain their required ranks, proving the theorem.

## H3 consequence

Permute the three axes to A,d,B and put r=ceil(AdB/(A+d+B-2)). A partition of B into even widths h_i>=10 with integers h_i<=K_i<=min(A,d), sum K_i<=r and

    h_i*(Ad-r) <= K_i*(A+d-2)

for every i suffices. Each block receives K_i full marks and r-K_i projected third arms. Any leftover points need only their third arms. The opens for all blocks intersect on the common original parameter space. As usual a nonzero actual Jacobian minor of degree at most 2AdB gives an integer-grid witness by repeated univariate interpolation. This removes loss within these blocks, not the general global partition problem. No claim of Lean verification or official acceptance.

Context: [Friedland](https://arxiv.org/abs/0805.3777), [Abo–Ottaviani–Peterson](https://arxiv.org/abs/math/0607191). The proof here concerns the superabundant side AND exact local interpolation; it does not infer a general theorem from finite witnesses.
