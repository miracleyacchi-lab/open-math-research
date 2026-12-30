# Repeated evaluation tuples beyond projective dimension: actual pure kernel span

30 December 2026 JST. Two exact elementary extensions of the independent-node pure quotient lemma. They establish genuine pure-spanned kernels of widths q=S0+h>S0 and full reduced tangent at selected radial pure marks. They do not establish universal weighted full-owner rank; an explicit shared-normal obstruction is stated below. Intended for noncoordinate macro local refinements.

Let actual base triple dimensions g1,g2,g3≥2, N0=g1g2g3, S0=g1+g2+g3−3. Use polynomial spaces degrees <g_i and S0 distinct common old nodes λ_s, the diagonal evaluations f(λ_s,λ_s,λ_s). Old kernel K has dimension N0−S0 (diagonal product degree≤S0 spans all degrees), and by elementary pure partition theorem it is spanned by saturated partitions I1⊔I2⊔I3 of these S0 old nodes with |I_i|=g_i−1, pure products of monic root polynomials P_{I_i}. Each such pure point has exactly one zero factor per old evaluation, and true reduced tangent rank S0 on old quotient: varying each factor covers its own g_i−1 old nodes independently. No tangent rank lost.

## 1. One anchor α, many β_j: extras (α,α,β_j)

Fix one old node α and h distinct other nodes β_j, 0≤h≤g3−1. Add h evaluations f(α,α,β_j) to the old diagonal evaluations.

Define ρ:K→C[t]_{<g3} by evaluating first two factors at α (the remaining vector in factor3). Its image is exactly H3={u:u(α)=0}, dimension g3−1. Containment because all old f(α,α,α)=0. Surjectivity: among old pure partition products with α∈I3, their first two factors evaluated at α are nonzero (their roots exclude α). All P_{I3} with |I3|=g3−1 and containing α occur because other labels can be partitioned with required sizes. These polynomials span (t−α) C[t]_{<g3−1}: choose g3−1 other distinct old nodes and take all sets of size g3−2 omitting one of them; after dividing t−α, their values at those chosen nodes form independent diagonal matrix. Thus image exactly H3, and h new evals independent on this image by univariate interpolation at distinct β_j≠α.

Let K1 be intersection of K with ker evalα in first factor tensor other two, K2 analogous. They are both spanned by actual old pure partition products with α assigned to factor1 or factor2 respectively. Indeed impose factor root α in that factor, divide that factor polynomial by (t−α), and ignore automatic old node α. At remaining S0−1 nodes the scaled diagonal evals are nonzero multiples of ordinary diagonal evals in shrunken factor dimensions (g1−1,g2,g3) or corresponding other, with sum projective dimension S0−1. The elementary saturated partition pure basis lemma applies exactly (also singleton shrunken dims). The remaining old evals independent, so dim K1=(g1−1)g2g3−(S0−1), similarly K2.

K1∩K2 has dimension (g1−1)(g2−1)g3−(S0−1): divide (t−α) from each of first two factors, old α automatic, remaining S0−1 evaluations nonzero scaled evaluations of products of degrees through S0−2, surjective onto S0−1 distinct nodes, even though not invoking pure span in this double-shrunken case. Then

    dim(K1+K2)= (g1g2−1)g3−S0+1
               = dim K−(g3−1)
               = dim ker(ρ|K).

As K1+K2⊂kerρ, equality. Hence the kernel of ρ is already spanned by genuine pure old partition products, all annihilating the new rows.

The new pure evaluation kernel is ρ^{-1}({u∈H3:u(β_j)=0 all j}). Its image subspace consists of polynomials divisible ∏_{α,β_j}(t−node), dim g3−1−h. For h=g3−1 zero image, K1+K2 suffices. Otherwise old partition products with I3 containing α and all β_j map under ρ to polynomials spanning precisely that image, by the same choose-omit-root basis argument after dividing the mandatory factors. Therefore the new kernel is spanned by actual old pure partition products annihilating every extra row, has exact dimension N0−S0−h, and we can choose a pure independent radial basis. Every such constituent pure mark retains full true reduced tangent rank S0 because its old diagonal projection already has rank S0.

## 2. Many anchors α_j, one β: extras (α_j,α_j,β)

Fix one old node β and h distinct other old nodes α_j, 0≤h≤g1+g2−3. Add evaluations f(α_j,α_j,β). The same conclusion: exact independent q=S0+h evaluations, pure-spanned kernel, full actual tangent S0 at the selected old partition basis.

Define ρ_C:K→A1⊗A2 by evaluating third factor at β. Image contained in ker scalar diagonal eval at (β,β). Its kernel K3 consists of K restricted to factor3 ker evalβ; divide by (t−β) and apply old saturated partition theorem to S0−1 remaining nodes and shrunken dimensions. Hence dim K3=g1g2(g3−1)−(S0−1), with genuine pure span exactly old partitions β∈I3. Dimension difference dim K−dim K3=g1g2−1 shows image is the entire {A1⊗A2 polynomial forms vanishing at (β,β)}.

The new h diagonal evals on this image at distinct α_j are independent because univariate products in A1,A2 span degrees through g1+g2−2, and h+1≤g1+g2−2 distinct node evaluations are independent. Their joint kernel is pure-spanned by the elementary evaluation kernel lemma for 2 factors at those h+1 nodes, β included.

We prove this image-kernel spanned by images of actual old partition products satisfying all new rows. Take any feasible partition I,J of mandatory set {β,α_1,…,α_h} between factors1,2, i.e. |I|≤g1−1, |J|≤g2−1. The mandatory product subspace contains factors with these roots and arbitrary polynomial multipliers of degrees ≤u=g1−1−|I| and v=g2−1−|J|. There are exactly u+v+g3−1 other old nodes. Among old saturated partitions, allocate u of these remaining labels to factor1, v disjoint to factor2, all others to factor3. Factor3 excludes β so evaluating at β nonzero, and all extra evals vanish because mandatory anchors assigned to 1 or 2. The projected mandatory-divided products with disjoint u/v roots span entire two-factor multiplier space: for a fixed choice of v roots in factor2, factor1 has at least u+g3−1≥u+1 remaining nodes; choose all sets of u omitting one from u+1 nodes to span degree≤u. Then vary factor2 v roots among at least v+1 available nodes, similarly span degree≤v. This proves full tensor subspace for that mandatory partition. Sum feasible partitions, using two-factor pure-kernel lemma, gives the whole image-kernel. Together K3 these genuine pure old partition products span exact new kernel in original tensor. Select independent radial basis; full reduced tangent S0 remains from old diagonal rows.

## 3. Explicit limitation for arbitrary full-owner weighted rank

The new pure kernel span and each owner's full tangent rank do NOT imply full weighted tangent rank across arbitrary last slots. For first pattern with h=1 extra tuple (α,α,β), a retained old partition's extra derivative is either zero (if ≥2 relevant roots), a scalar copy of old α-coordinate (factor1/2 unique zero), or scalar copy of old β-coordinate (factor3 root). Every full owner reduced tangent hyperplane in q=S0+1 therefore contains the same subspace W of dimension S0−2 where old α,old β,extra entries all zero. For M=D+1 owners with generic true last vectors, their weighted rank≤(S0−2)D+2M=S0D+2, whereas expected min((S0+1)D,MS0) exceeds that for 3≤D≤S0 and S0>2. Thus this quotient alone cannot prove arbitrary full-owner mixed rank, despite genuine pure-radial basis and every individual tangent full. Similar shared-coordinate limits can arise for many extras; directional labels or another actual quotient geometry must be used. No complete macro or global AOP claim.

The second pattern delivers paired old/extra coordinates at the distinct anchors α_j and can be used in local external directional rank constructions, but those rank results need their own actual assignments and proofs.
