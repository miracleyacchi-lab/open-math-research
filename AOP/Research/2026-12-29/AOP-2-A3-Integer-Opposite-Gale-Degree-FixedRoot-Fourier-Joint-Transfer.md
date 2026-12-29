# Exact a3 nonintegral Gale degree at an integer opposite ratio: fixed-root Fourier joint transfer

30 December 2026 JST. New unconditional expected tangent rank theorem in an arbitrary integer family (including true perfect opposite-affine seeds), using the exact conic Gale criterion and actual pure-diagonal cross channel. Independent review of this entire new theorem pending. No numerical rank experiment.

## 1. Statement and actual baseline

Use dimensions and notation b,c,r,p,q,u,v from the exact three-axis conic Gale reduction: b,c≤r≤2b,2c, p=r-b, q=r-c, u=2b-r, v=2c-r. Assume
    p=k u+h,  0<h<u,  k≥1,
    P=k+1,   v=Pq,   q≥2k+3.
Then the true generic tangent span at r points of C³⊗C^b⊗C^c has expected dimension min(3bc,r(b+c+1)). The result is at the literal rank r, valid on either side of expected critical. No assumption of integrality of p/u. Note r=v+2q=(P+2)q, p/u lies strictly between k and P, and r=2p+u.

Use u-h=z short X groups with k pivot pairs and one free label (size s0=2k+1), h long groups with P pivot pairs and one free label (size s1=2k+3). These partition the r physical labels. Choose pairwise distinct t_i to be ALL r-th roots of unity. The value θ_i=t_i^{-(P+2)} ranges over all q-th roots of unity, with exactly P+2 physical positions per θ (residue class). Assign these physical labels to the X groups so that each group has distinct θ_i: order groups arbitrarily, run through residue indices ν=0,...,q-1 cyclically, allocating consecutive residue positions to each group, using a fresh physical copy of that residue at each occurrence. Since the total allocated labels is r=(P+2)q, each residue occurs exactly P+2 times in the full sequence, no copy shortage. Since every group size≤s1≤q, its consecutive residue segment has no repetition, even at wrap. Assign pivot pairs and free label within each group arbitrarily. No physical label omitted or duplicated.

Take the exact disjoint-group X chart, x_{f_g,a}=1 for pairs in its own group and zero otherwise. U basis U_g supported on its group I_g, nonzero on all of I_g by the distinct-root interpolation formula. Choose P distinct poles ζ_j disjoint from all t_i and actual Q_i=sum 1/(t_i-ζ_j). For each group F_g(a,j)=P_a(t_{f_g})/[(t_{i_a}-ζ_j)(t_{j_a}-ζ_j)(t_{f_g}-ζ_j)], P_a(t)=(t-t_{i_a})(t-t_{j_a}). By private-pole minors (valid for ANY fixed distinct physical t), all F_g simultaneously generic full row rank in ζ: each row has its private first or second pivot pole, so evaluation determinant or selected rectangular minor nonzero. In particular F_s short has kernel line ℓ_s, and F_h long invertible. Choose a rational local representative ℓ_s where needed. Actual Y and B_* below.

## 2. Square rational-evaluation stack and exact Fourier inverse

Set Y_{i,a}=t_i^{(P+2)a} for a=0,...,q-1, and D_j=diag(1/(t_i-ζ_j)), D=diag(t_i). Let V=ker Yᵀ∩ker YᵀD (dimension v). The full stack B_full=[Yᵀ;YᵀD;YᵀD_1;...;YᵀD_P] is square of size (P+2)q=r and invertible: multiply columns by the common nonzero polynomial denominator
    Z(t)=∏_{j=1}^P(t-ζ_j).
For each a the functions t^{(P+2)a} times {1,t,1/(t-ζ_1),...,1/(t-ζ_P)} give after multiplication by Z a basis of consecutive-degree polys from (P+2)a to (P+2)(a+1)-1. The basis assertion follows from Z,tZ and the P Lagrange numerator quotients Z/(t-ζ_j). The whole stack becomes, after invertible row basis change, the ordinary square evaluation matrix for degrees 0,...,r-1 at the r distinct roots. Thus it is invertible, [Y,DY] has rank 2q, and B_*:V→C^P⊗C^q is now an isomorphism (dim v=Pq). The primal B has nonzero columns: deleting any row from Y leaves rank q because for each q-th root t_i^{P+2} there are P+2 copies and at least one remains, giving the q-square Vandermonde determinant. Primal A nonzero/rank from the exact X chart as before.

In a short group, the L kernel consists of v_s∈V with B_* v_s=ℓ_s⊗q_s for q_s=(q_{s,a})∈C^q arbitrary, before diagonal constraints. Put Q_s(y)=Σ_{a=0}^{q-1} q_{s,a} y^a. We compute the exact coordinate inverse of the stack. Define the moments
    m_{a,d}=Σ_i v_s(i) t_i^{(P+2)a+d}/Z(t_i),  d=0,...,P+1.
Within each block a the linear functional of polynomial numerators must vanish on Z,tZ and take values (ℓ_s)_j q_{s,a} on Z/(t-ζ_j), by the defining stack equations. The unique such functional on degree≤P+1 polynomials is
    f↦ q_{s,a} Σ_j (ℓ_s)_j f(ζ_j)/Z'(ζ_j).
Indeed evaluation at ζ_j kills Z,tZ, and Z/(t-ζ_l) evaluated at ζ_j is δ_{jl} Z'(ζ_j). Thus
    m_{a,d}=q_{s,a} Σ_j (ℓ_s)_j ζ_j^d/Z'(ζ_j).
The r-th root Fourier inverse gives
    v_s(i)=α_s(t_i) Q_s(θ_i),
    θ_i=t_i^{-(P+2)},
    α_s(t)= (Z(t)/r) Σ_{d=0}^{P+1} Σ_j (ℓ_s)_j ζ_j^d t^{-d}/Z'(ζ_j).
Every power 0,...,r-1 occurs exactly once as (P+2)a+d; the factor 1/r and exponent sign are the exact inverse of evaluations at all r-th roots (Σ_i t_i^e is r if r|e, zero otherwise). No external diagonal constraint omitted in this inverse.

For every fixed physical node t_i, α_s(t_i) is nonzero for generic ζ. To prove this without varying any t_i, in the chosen short group with P−1 pivot pairs bring poles ζ_1,...,ζ_{P-1} individually toward one private pivot per distinct pair, choosing the OTHER pivot of a pair if the tested t_i equals one of them. These limiting chosen pivots are pairwise distinct and all avoid t_i. Keep ζ_P generic distinct away from every physical t and these limits. Scaling each row of F_s by its corresponding vanishing pole distance makes the first P−1 columns tend invertible diagonal, last column→0. Hence the kernel line (normalized by last coordinate1) tends e_P. At the tested t_i the denominator Z'(ζ_j) has finite nonzero limiting values, and Z(t_i) has finite nonzero limit by the pivot avoidance. Thus α_s(t_i) tends
    Z_lim(t_i)/(r Z_lim'(ζ_P)) · Σ_{d=0}^{P+1}(ζ_P/t_i)^d,
nonzero for generic ζ_P (finite exceptional roots). The kernel normalization chart is valid near that degeneration, proving non-identical vanishing of α_s(t_i) on the rank-open. One may use a cross-product/minors representative of the kernel line throughout; changing nonzero scalar does not affect any claimed nonzero. For every short s and physical node t_i the nonzero condition follows on the common irreducible pole parameter space, so a finite intersection with all F_g ranks and pole avoidance is nonempty. This includes the source's own free/pivot labels, not just its complement.

Consequently the literal source diagonal constraints v_s|I_s=0 are precisely Q_s(θ)=0 for the s0 distinct residues occupied by I_s. Evaluation on all q-th roots is an invertible q-square Vandermonde transform on degree<q polys. Therefore a short source's combined kernel is freely parametrized by one scalar Q_s(θ) for EACH residue not occupied by that source, all others exactly zero. Its dimension is q-s0. For long groups, F_h invertible and B_* isomorphism give L invertible on V, so combined cokernel consists of precisely s1 diagonal positions (the graph quotient from earlier source), no W pole quotient. The baseline whole kernel/cokernel decompose as these source variables and target diagonal rows.

## 3. True pair transfer and nonzero coefficients at the same fixed roots

Use the exact physical short→long free-X perturbations of the prior cross-transfer note, choosing the special pole vector λ_hs=ℓ_s for each ordered short-source/long-target pair, times a freely chosen scalar γ_hs. This is legal provided all row components F_h diag(g)ℓ_s nonzero, with g_j=(t_{f_h}-ζ_j)/(t_{f_s}-ζ_j); then ξ values unique by the explicit formula. We verify these nonzero conditions and the pure diagonal scaling even at the fixed Fourier roots, rather than relying on free t variation.

Let s=t_{f_s}, f=t_{f_h}, x,y the target pivot pair. Define
    R(z)=Σ_j (ℓ_s)_j /[(x-ζ_j)(y-ζ_j)(z-ζ_j)].
Bring first P−1 poles toward private source pivots as above (avoid source free, target labels and last pole; automatically distinct source pivot vs these physical nodes), so ℓ_s→e_P. For z=s,f, all denominators of every term remain finite nonzero. Therefore R(z) tends 1/[(x-ζ_P)(y-ζ_P)(z-ζ_P)], nonzero. This establishes the required row nonzero condition (cross row proportional to R(s)). The pure diagonal response on target free label is -v_s(f_h), and at target x is the coefficient
    d_x=(f-y)/(y-x) · [(f-x)R(f)/((s-x)R(s))-1]
times v_s(x), with analogous y swapping x,y. These follow from literal ξ=(f-x)(f-y)R(f)/[(s-x)(s-y)R(s)] and subtracting the baseline target U_h interpolation coefficient (since λ=ℓ_s means normalized L response is B_*v_s). At the pole limit the bracket in d_x becomes
    (f-x)(s-ζ_P)/[(s-x)(f-ζ_P)] - 1
whose numerator is (f-s)(x-ζ_P), nonzero for generic ζ_P by distinct physical nodes. Same for y. Hence all target coefficients are nonzero generic in the common pole parameters even with fixed roots. Combine all finite nonzero conditions (F ranks, α values, row components, pure coefficients) on the same irreducible pole space; each proved nonempty, intersection nonempty. There is no assumption of independently moving physical t roots, no separate pole set by group in the final witness.

The actual first-order transfer from source s to target diagonal row at label i∈I_h is now
    γ_hs · d_{hs,i} α_s(t_i) Q_s(θ_i),
with d,α both nonzero. If θ_i occurs in source I_s, this variable is zero by actual source constraints; otherwise the allowed scalar Q_s(θ_i) is independent of its values on other free residues. All γ_hs are independent freely chosen actual pair perturbation scales, but the same γ_hs is used across all physical labels of that target/source pair, as required.

## 4. Joint transfer decomposes into residue blocks with exact common rank

Fix a residue θ. Let m_θ be the number of physical labels of θ in short groups. Each short group has distinct residues, so exactly m_θ short groups are forbidden at θ; the number of source scalar variables in this residue is z-m_θ, where z=u-h is total short groups. The number of target diagonal rows at θ is P+2-m_θ, since there are exactly P+2 physical positions at every residue and all labels belong to a short or long group. Each such target row belongs to a distinct long group (each group distinct residues). For every eligible source and each target row, the transfer matrix entry is exactly one independent γ_hs times a nonzero known coefficient. Within this single residue block, distinct entries have distinct pair indices (h,s). Thus a square minor of order min(z-m_θ,P+2-m_θ) has determinant a nonzero polynomial in those variables, e.g. its permutation monomials are distinct with nonzero coefficients. The block has this maximal possible rank on a nonempty open, including empty dimensions. Variables may recur in OTHER residue blocks; we do not choose them independently there. A finite intersection of their nonempty determinant opens in the one common γ parameter space is nonempty. This proves all residue block ranks simultaneously for one actual perturbation.

Their signed source-target difference is constant:
    (z-m_θ)-(P+2-m_θ)=z-(P+2)
in every residue. So summing the block ranks gives exactly the minimum of the total source and total target dimensions, with no mixed-sign loss. Totals are z(q-s0) and h s1, difference
    q(z-(P+2)) = uv-pq-r.
(The equality follows also from u+2p=r=(P+2)q and p=k u+h.) Thus the genuine first-order combined kernel→cokernel transfer has maximal rank. By the ordinary Schur complement rule at the baseline pivot, a nonzero maximal transfer minor is the leading coefficient of a maximal combined M minor for generic nonzero ε (choose ordinary independent baseline row/column pivots, then rank of leading Schur remainder). Hence the fully actual deformed combined matrix has rank min(uv,pq+r). The exact augmented conic Gale criterion then produces a physical full expected tangent rank at a generic nonzero conic perturbation parameter. These are two separate successive physical rank opens, both nonempty; no arbitrary abstract gluing assumed. This proves the stated theorem.

## 5. Consequence and exact limits

For fixed P≥2, exact perfect shapes with v=Pq require c=(P+1)q, r=(P+2)q, and perfect equation r(b+c+1)=3bc gives
    (P+2)(c+1)=(2P+1)b, i.e. c+1=((2P+1)/(P+2))b.
At such perfect integer shapes, z=P+2 by the exact room equality, and for sufficiently large compatible q the hypotheses 0<h<u, q≥2k+3, b,c≤r≤2b,2c, k=P-1 hold. The ranks at those perfect shapes are therefore unconditionally expected, and all ranks at each such shape follow by deleting/appending. This gives a different affine offset from c=((2P+1)/(P+2))(b+1) of the integer p/u theorem. A swapped affine-ray propagation for all nonperfect integer points is an OPTIONAL further corollary requiring the exact packet/seed bridge for slope <1; not asserted in this source pending that separate check.

Nonintegral v/q (or q too small for the cyclic partition) remains outside this theorem. Literal v=Pq is required for the square Fourier invertible stack and residue allocation. No blanket a3 result, no extrapolation to arbitrary dimensions or Lean proof.
