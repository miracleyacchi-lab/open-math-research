# RECT-H3 G37 — one additional label removes the cyclic divisibility condition at deficits 1 and 2

2026-12-15 JST. Work on the actual tangent-space construction, not on the noncontainment Gale branch. The shared ledger records all canonical positive budgets, all a=4, and a=2s with s dividing R as closed. This is a new extension of the last result; it does not solve all remainders.

## Theorem G37

Let a=2s, s>=3, a<=b<c<(a-1)(b-1), L=a+b-2, c>L. Suppose an integer m satisfies

    delta = 2bc-m(L+c) in {1,2}.

Then rectangular H3 holds. The true critical rank is R=sm+1 (hence s does NOT divide R), without any further conditions on a,b,c or the canonical negative index. All vector-space arguments are over characteristic zero. The only imported geometric statements are the actual-row divided-difference identity, quotient freedom, and the intermediate full/partial transfer rank lemmas of the pinned cyclic-even proof (see DEPENDENCIES.md); we do NOT apply its equal-rank theorem outside its assumptions.

## 1. Numerical preparation

Since 0<s delta/(L+c)<1, R=ceil(abc/(L+c))=sm+1. Write

    D=m-b, k=2b-m, ell=c-m, H=sk-L, v=sm-c.

Then m>b: otherwise delta>=b(c-L)>=b>2. Also m<c since 2b<L+c, m<2bc/(L+c). The strict upper bound on c gives L+c<2sb, so k=(2bL+delta)/(L+c)>L/s and H>=1. In particular k>=4 and m-k=2D>=2. Consequently

    kc=mL+delta,  kv=mH-delta,  v>=H>=1.

Let w=floor(D/(k-2)), f=w(k-2), d=D-f. From H=(s-1)k-D-2s+2>=1, w<=s-2, so 0<=d<k-2. Use s two-planes and m old labels per plane, with one additional label in the ambient tensor space. Keep the exact cyclic transfer of the pinned proof: each old group sends full transfers to the next w planes, partial transfer to the following plane.

At a fixed target, after the w full sources vanish, its third quotient has length ell'=c-(w+1)m. Put N=(s-w-2)m, the number of old labels not yet used at this target. Direct expansion gives

    k ell' - m(d+2) = 2N+delta > 0.

Thus ell'>0. In particular the pinned partial-transfer rank lemma is used in its *full row rank* case (not its critical-rank corollary).

## 2. Actual rank test with the additional label

For the first sm labels take the deformation of the pinned cyclic-even proof. The ordinary A arms of the additional label at its unconstrained pair (y,z) give two independently usable ordinary rows on EVERY target plane, by choosing the replacing first vector in that plane. This remains true throughout the two normalization limits: neither the additional label nor these A rows is deformed. We may ignore its B and C arms, which could only add constraints. At zero order the older labels enforce the same target conormal F: C modulo the target's own m vectors, with values in the k-dimensional annihilator K of its m old radial products. The full-source eliminations and partial derivative projection of the pinned proof depend on neither the final slack inequality nor the additional label. They leave maps F:C'->K where dim C'=ell', with m(d+2) independent scalar tests from the partial source. Thus the residual dimension is 2N+delta. It remains to kill it by the N old ordinary paired labels and the additional one.

We use the following two facts, spelled out to track genericity.

(i) For a generic quotient pencil P1+tP2:B->K*, every projective combination of P1,P2 is surjective (k<b; the companion pencil is a witness). If a space of maps has some evaluation image of dimension at least two, a freely generic ordinary pair removes two dimensions. Indeed restrict the images to a two-dimensional subspace, then every nonzero combination of the two maps B->its dual is surjective. If the outputs were dependent for every y, the second map would be proportional to the first (test two independent outputs, their sum, and the kernel), a contradiction. If a nonzero space has dimension one, a freely generic pair removes it. And if a space of dimension >=2 has evaluation image of dimension at most one everywhere, all its maps have image in a common line: a rank>=2 map would make every other map its scalar multiple by the same linear argument; two rank-one maps with distinct image lines have independent outputs at a common generic argument.

(ii) For any finite collection of independent ordinary pairs, any ceil(k/2) of the middle vectors give rows spanning K* generically: these middle vectors are independent in B, and P1,P2 are free quotient matrices in the nonempty open of their genuine rank-one realizations. Similarly the projected third vectors are in general linear position. Here and below every generic condition is an open of the same unrestricted configuration parameters. Each source-target specialization used to establish one condition proves a nonzero minor; it need not coincide with the specialization proving another.

If w<=s-3 then H>k-2 and v>=H>=k-1. Any nonzero rank-one F=theta otimes alpha that survives the final test would need alpha to vanish at every projected third vector among the m partial labels, N remaining old labels, and the additional label, except at most floor((k-1)/2) labels (by (ii)). But

    m+N+1-ell' = sm+1-c = v+1 >= k.

Hence at least ell' such third vectors must be killed, impossible for nonzero alpha. Take the N+1 as-yet-unused labels successively generically. If their evaluation images have dimension >=2, (i) cuts the initial dimension 2N+delta<=2(N+1) down to zero, with the dimension-one case automatic. If a common-line case occurs at any step, every surviving map subsequently is rank at most one, and the just-proved final rank-one exclusion forces zero. Thus the target is killed.

If w=s-2 then N=0 and only delta dimensions remain after the partial test. For delta=1, (i) settles it. For delta=2 one must not assume that a generic paired evaluation necessarily removes two dimensions; the next section excludes even a single rank-one map from the partial-test kernel in this case.

## 3. The last partial source: exclusion of rank-one residuals

Now w=s-2 and d=k-2-H. Take j=ceil((k-d)/2)=ceil((H+2)/2), so j-1<=H<=v and j<=k<=m.

We prove that for ANY specified j of the m partial-source labels, the union of the ordinary and projected partial derivative rows at those labels spans K* generically. This is a statement about row vectors at the target, before contracting with the projected third vectors.

Use the source's monic moment markers from EVEN_FOUR.md with an initial block of k consecutive retained exponents and D blocks each of one retained exponent followed by a marker. There are exactly k+D=b retained positions and b+D=m positions altogether. For the source middle columns y_i take the evaluations of the retained monic polynomials at distinct nonzero t_i. In the marker extraction basis, the identity for l=1 gives Y diag(t) w_a exactly the coordinate vector preceding marker a. In each full recipient use the t_i^2 e1 perturbation. Its quotient P1 sends its designated k-2 predecessor coordinates to separate first k-2 directions, other predecessor coordinates to zero, and P1,P2 on the initial constant coordinate to the two last directions; all remaining values zero. The ordinary rows span modulo the first k-2 directions, so the combined full-column elimination has exactly the unassigned d marker coordinates as left kernel, at EVERY label. This is the specialization in cyclic-even §1.

For the partial target ALSO choose the perturbation t_i^2 e1. Upon completing the divided difference diagonal term by the ordinary A arm, its projected derivative rows are exactly P1 of the d unassigned predecessor coordinates, modulo the two ordinary rows. Set those d predecessor images to d independent directions and all remaining predecessor images (and all P2 predecessor images) to zero. On the initial k coordinates the maps P1 and P2 are free. The initial evaluation vectors at any specified j labels are independent by the monic Vandermonde argument. Thus the two ordinary rows at these j labels can have arbitrary components modulo the d fixed directions, and 2j>=k-d suffices to span the remaining quotient. Appending the d completed rows gives rank k as claimed. The completed diagonal terms are ordinary row multiples, not freely chosen extra tests. The full-recipient quotient specializations are independent of this target quotient (the partial target is not a full recipient of its partial source). Each of these rank tests is therefore nonzero on the genuine parameter space, by the quotient-freedom lemma. Intersect the finitely many opens for all j-subsets and with the independent full-row-rank partial interpolation open of §2. No specialization is required to meet all conditions simultaneously before taking the open intersection.

For rank-one F=theta otimes alpha, a partial label either has alpha(zeta_i)=0 or every one of its per-label vector tests annihilates theta. The latter can occur on at most j-1 labels by the spanning claim. Since now ell'=c-(s-1)m=m-v, at least m-(j-1)>=m-v=ell' projected third vectors must be killed. General linear position forces alpha=0. Hence no nonzero rank-one map survives the partial test. In particular a two-dimensional kernel cannot be a common-line space, so (i) kills it using exactly one added paired label.

## 4. Return to the actual tangent space

Each target has zero residual on a nonempty open of the same unrestricted old labels and the added pair. The finite intersection is nonempty (irreducibility of the common affine parameter space, with denominators restricted to nonzero opens). The projected partial rows are obtained by removing pivots of the true full-column equations on the ordinary-arm kernel and dividing by the partial-transfer parameter, as in cyclic-even §1. The first-order rows are derivatives of exact zero-at-order-zero row combinations in EVEN_FOUR §1. Consequently full rank of the limiting system gives full rank at some nonzero deformation parameters of the genuine tangent matrix, not merely of an abstract scalar assignment. Use the standard maximal-minor grid bridge in the pinned dependency: a nonzero maximal minor is an integer polynomial with total degree <=2abc, hence nonzero at some integer grid point (with the usual finite-difference proof, or univariate interpolation in each variable). The actual full-rank tangent witness yields the required H3 by the established bridge. No reliance on a floating-point or finite-dimensional extrapolation.

## 5. Explicit two-index infinite negative-budget family

For arbitrary integers s>=3, n>=s and delta in {1,2}, set

    a=2s, k=2n(n+2s-2)+delta,
    b=k+n, m=k+2n, L=k+n+2s-2,
    c=k+3n+2s-1.

Then c>L and kc=mL+delta, so delta=2bc-m(L+c). The strict upper bound follows since (a-1)(b-1)-c=(2s-2)k+(2s-4)n-4s+2>0. Also R=sm+1 and E=sk-1. We have

    E-(s-1)L = k-(s-1)(n+2s-2)-1 > 0,

using n>=s, whereas E<f(s)=s(L-s+1). Therefore the standard index is s-1, and this entire two-index family is in the canonical negative region. The earlier even cyclic theorem requires s|R, which fails throughout. The all-positive theorem cannot cover this family. Not claimed to lie outside every earlier sufficient condition; no full ledger-wide difference-set/newness audit is asserted.

## Scope

All a even, c>L, equal-count deficit delta=1 or 2 under the displayed conditions; the a=4 case remains the previously closed parallel theorem. This is NOT all nondivisible ranks, nor all odd a, nor a full exclusion of the noncontainment Gale branch. The elementary regression and small actual modular tangent witnesses are separate from the all-parameter proof. No Lean, independent external audit or official submission/acceptance.
