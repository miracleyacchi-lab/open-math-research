
# Relaxing the evaluation-row bound in the rounded weighted Gale theorem

Actual-factor mathematical extension, 2026-12-29. It uses the independently audited exact LCM capacity theorem (AOP-Rounded-Weighted-Gale-Component-Packing-20261229.md), with only the local conormal evaluation/pole stage replaced. This note itself awaits independent audit; no Lean run, H3 result, or publication priority assertion.

Fix the previous notation k≥3,q≥2,0<s<q, p=q−s,g=gcd(q,s), old dimensions d,b≥k with d+b−2=(k−1)q. Let r0=db−kq, a=d+s, r=ab−kq−s. Keep the previous gates r0≥(kq+s)/g and source degree bound p/s≤k if s|p, otherwise ceil(p/s)+1≤k. Instead of requiring q≤d−1 and b−1≥(q+s)/g, the following alternative suffices:
 
    m=ceil(q/(d−1)),
    b−1≥(m+1)((q+s)/g−1).

Then for every c≥1 the generic affine tangent rank at r ordinary pure triples of format (a,b,c) is min(abc,r(a+b+c−2)), with the same actual weighted Gale reduction. Transpose allowed. For m=1 the old shared-single-auxiliary gate is usually sharper; the present proof is intended for m>1. It also composes with the split-axis proof by using the appropriate bound and auxiliary count in each active orientation separately.

## The exact local replacement

Take the prescribed old source and target bins and positive edge amounts of a bounded LCM component. The number T of pole labels (one per edge and one reservoir per source) satisfies T≤(q+s)/g−1 by the existing interval-overlap argument. Choose m auxiliary vectors u_{i,1},…,u_{i,m} in B independently for every pole label i. Impose independence of all pole y_i and all these auxiliaries, and require that no other old y_i lies in their span. These conditions are nonempty open because their total count (m+1)T≤b−1 by hypothesis. They can be imposed together with the matched old direct sums and the following evaluation rank conditions on the same irreducible parameter space.

For each pole mark i, the evaluation map

    E_i:N_i^0 → (A0*)^m, F ↦ (F(-,u_{i,1}),…,F(-,u_{i,m}))

is injective generically. A kernel form descends to old A0/<x_i> and B/<y_i,u_{i,1},…,u_{i,m}>. The remaining r0−1 generic rank-one evaluations in that quotient attain maximal rank (pure evaluations span the dual). Consequently the kernel dimension is

    max(0,(d−1)(b−1−m)−(r0−1))
    = max(0,q−m(d−1)) = 0.

Here the joint independence gate ensures the quotient dims are legitimate, and the finite evaluations rank-open proof occurs in the very same common old factor+auxiliary parameter space. We choose all old factors and auxiliaries in the simultaneous nonempty opens, not unrelated E_i matrices.

Choose χ0 annihilating the full selected span but nonzero at all nonpole old y_i, and χ1,f0 as in the prior proof, with χ0(f0)=1, χ1(f0)=0, χ1(y_i)≠0 at all pole labels; χτ=χ0+τχ1. For each pole i include in a common basis of ker χ0 the m vectors u_{i,j} and the additional vector y_i−Σ_j u_{i,j}. These basis vectors are jointly independent: the transformation from the independent list of y_i and u_{i,j} is blockwise invertible. Complete to a basis and move all basis vectors into ker χτ by subtracting their χτ value times f0. Then each pole y_i has moving basis coefficients 1 on exactly its own m+1 directions, 0 on all others, after subtracting χτ(y_i)f0. Every nonpole denominator stays nonzero as τ→0.

Use the actual enlarged-row pure pairs (e_l−v_{l,k},w_k(τ)) of the earlier graph chart. In each new row l choose v freely and independently on the m directions u_{i,j} of each individual pole, and choose v=0 on the remaining y_i−Σu_{i,j} directions and all unused basis vectors. The leading residue of this pole's graph functional in row l is a nonzero scalar multiple of

    F ↦ Σ_j F(v_{l,i,j},u_{i,j}).

The scalar is −1/χ1(y_i). Since the combined evaluation E_i is injective, its dual maps tuples of test vectors v_{l,i,j} onto N_i^0*. Since each old source relation space projects isomorphically to each member normal, the row is an arbitrary linear functional on that source relation. All choices are independent across pole labels and lane rows because the v's occur on disjoint literal basis directions. Nonpole graph coefficients stay bounded, and underbin quotient graph maps stay bounded. No cancellation from other pole labels occurs in a pole's leading coefficient because its moving basis decomposition has support only on its own vectors.

Thus the exact independent edge-delivery and reservoir row construction in the audited LCM proof applies, including the regular kernel chart for τ times the relation map and the joint target coordinate slots. We have produced a nonempty open for every bounded component on the true r-pair space. Global derivative rank then follows by simultaneous finite intersection of these opens and the same LCM blocks, and Schur elimination achieves the exact Gale rank. Full-row-rank G with every coordinate vector outside its row span is a nonempty open since c≥1, so remains compatible with any achieved nonzero minor and gives all last marks nonzero. This proves the theorem under the new alternative gate.

## Strict extension example

Take k=5,q=7,s=2, old d=5,b=25. Then g=1,p=5,m=ceil(7/4)=2; old L=28=(k−1)q. r0=90≥(kq+s)/g=37. Source degree bound ceil(p/s)+1=4≤k. The largest T is 8, and b−1=24=(m+1)T. Thus the new theorem applies and gives a=7,r=138,D=37,L=30. For c=112, ambient 19,600 and affine rank 19,596, slack4<T=142; r is the actual critical floor and 25 does not divide r. The old one-sided shared-auxiliary theorem fails its q≤d−1 gate in this orientation; in the transposed one-sided orientation the unchanged small axis has width 7, violating b−1≥(q+s)/g=9. Splitting the two increments also leaves the pre-enlarged small dimension≤6 and fails the appropriate evaluation condition. This example illustrates a strict widening of that proof's parameter gate only; there is no claim to exhaustive literature priority.

## Further limits

The separate auxiliary bound grows with m and may fail for small axes or large number of poles. Do not infer any arbitrary auxiliary theorem from the count alone. The common one-auxiliary construction remains useful whenever q≤d−1. The complementary unmatched regions and the general AOP conjecture still need additional geometric constructions.
