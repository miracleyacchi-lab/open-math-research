# Arbitrary first dimension: three independent moment maps with one pure spare literal channel, cyclic Hall packing, and a continuous near-half interval

30 December 2026 JST. New exact mathematical argument, offered for independent audit, not a Lean acceptance. It uses the previously independently audited arbitrary-left-density low chunk and paired-polynomial actual high-row/reciprocal-stack construction, and the pinned width-three Kronecker maximal-rank theorem. No H3 Lean work. The new contribution is the GLOBAL literal rank, with no denominator restriction, using one polynomial spare channel vanishing at all three moment poles. We do not assume independent arbitrary literal matrices.

## 1. Exact finite theorem and its inherited physical chart

Let a,b,c,r be positive integers, n=floor(r/b), h=r−nb,z=b−h, A=a−n,d=A−2, K=A c−r, c=2K+f, w=c−K, E=K−n(a−2), P=a−2=d+n, F=(n+1)P. Assume
- n≥4, A≥4, 0<h<b, K>0, E>0, f≥0, 2K≤A f;
- z>ceil((n−1)/(d+1)), E≥(n+1)P;
- let z_A=ceil(h w/E), e_A=z_A E−h w, t=z−z_A. Require z_A≤z, t≥3P;
- h≤z_A−1, E≤w, and all width-three moment gates
  h²+z_A²≤3h z_A, h²+(z_A−1)²≤3h(z_A−1), E²+w²≤3Ew.
Then the generic actual span of the r Segre tangent spaces in C^a⊗C^b⊗C^c has dimension min(abc,r(a+b+c−2)), both signs including equality.

Here are the exact parts inherited from the previous physically audited polynomial reduction. There are z low groups of n points and h high groups of n+1 points, all on actual rational-normal A factors, with physical polynomial P_j of degree n for low group j and P_H of degree n+1 for high group H. The simple roots are the actual scalar A labels. The low combined constraints remove exactly n(a−2) variables in EACH of the z common K-dimensional source coordinates. The reserved-input construction of the general multibase low proof uses the actual ordered-pair X differences, with at most ceil((n−1)/(d+1)) cyclic chunks per source; z greater than this number guarantees the requisite offdiagonal distinct destinations. Thus at the coherent witness we retain the common physical coordinate space R=C^E on a designated complement of n(a−2) coordinates. The low rank at this stage is maximal and uses genuine source relations.

Use three distinct nonzero moment poles ζ_1,ζ_2,ζ_3, distinct also from physical nodes. The paired-polynomial actual reciprocal-stack theorem with three poles, whose capacity gate is (3−1)K≤A f, gives arbitrary moment maps M_l:R→C^w (l=1,2,3) and still the globally independent scalar X_{H,p,i} coefficients used by the high literal rows. This is a joint physical rank-open/dominance construction, not a claim that a matrix can be freely substituted in a tangent map. The normalized high moment rows are
    W(G)_H = sum_{j,l} B^l_{Hj} M_l G_j,
where G_j∈R, each scalar B^l_{Hj} is independently adjustable as the actual free polynomial N_{Hj} evaluated at ζ_l (after the nonzero scalar normalizations of the prior formula), and G=(G_j)_j.

In the actual high literal rows, at high label p with scalar s=t_{H,p}, source j appears through polynomial multiplication in a target polynomial of degree≤d+n−1=P−1:
    sum_{i∈R} X_{H,p,i} G_{j,i} h_{i,s}(u) J_{Hj,s}(u),
    h_{i,s}(u)= [normalized degree-(d+1) power at λ_i and its value at s divided by u−s],
    J_{Hj,s}(u)= (N_{Hj}(s) P_j(u)/P_j(s)−N_{Hj}(u))/(u−s).
The precise orientation of h in the earlier formula can be absorbed by multiplying a nonzero common scalar row or uniform coordinate signs; at s=0 it has coefficients
    h_{i,0}(u)=sum_{v=0}^d c_v u^v λ_i^{d−v},
    c_v=(-1)^{d−v} binom(d+1,v+1) ≠0.
Each high literal row at a high label is therefore P scalar coefficient rows. This identity uses the true normalized divided-polynomial row after the physical conormal Schur reduction (no denominator t_{H,p}−t_{H,p'} survives inside this normalized row); poles at P_j(s)=0 are excluded. Inherited source must be used with its exact signs/normalizations. One can set the other moment-only or reserve coordinates to zero at specialized witnesses; maximal rank opens are then intersected in the same irreducible actual parameter space. The low chart, literal formula, arbitrary moments jointly with X, and exact lift of the normalized ranks to the unrestricted tangent dimension are inherited facts, not reproved here. We now supply the missing global coupled rank.

Free N_{Hj} has degree≤n−1. Since n≥4, after fitting its three moment-pole evaluations we can add the independent spare parameter
    τ B^*_{Hj} N_*(u),  N_*(u)=prod_{l=1}^3(u−ζ_l).
The nonzero moment normalization is fixed by the actual geometry; N_* vanishes at all three poles, so the spare has identically ZERO effect on W, not just a limiting zero. All B^*_{Hj} are independent physical coefficients per ordered pair; they are not separately variable among the n+1 labels of H. In the high literal rows, divide by τ and let τ→∞, so the moment-interpolation portion disappears. A nonsingular maximal minor in this spare limit is a nonzero actual rational minor for finite τ. This is the usual polynomial leading coefficient argument, respecting the earlier low rank/open reduction.

## 2. Moment rank plus one active projection

Split the z low groups into z_A active and t inactive. Set all three B^l on inactive groups zero. On active groups the inherited width-three theorem gives full row rank h w for W. It also gives injectivity on the first z_A−1 active groups: the number of those columns is (z_A−1)E<h w and the displayed width-three gates hold separately. Both are nonempty rank opens on the SAME three pairs of maps; the latter chart is the restriction obtained by deleting the last source block. Consequently the active kernel K_A has dimension e_A∈[0,E), and projection to the last active source coordinate R is injective. Denote its image U_A⊂R. The whole moment kernel is exactly K_A⊕R^t.

We may arrange U_A to be ANY specified e_A-plane in R: precompose each M_l by the same invertible endomorphism of R (inverse of a chosen GL change of coordinates). This is still an allowed common collection of moment maps and preserves the two rank conditions. Their actual joint parameter space with the literal X is dominant by the reciprocal-stack theorem, so a prescribed GL choice is legitimate as an ideal minor witness; release to genuine generic data at the end. This does NOT change the actual physical R coordinates or replace literal evaluation by a GL-independent invented matrix.

Use spare B^* only on the t inactive groups and the last active group. Then on K_A⊕R^t the new literal block depends only on t independent R vectors and the last active vector in U_A, exactly. It is enough to show this block has rank min(hF,tE+e_A).

## 3. Specialization to true monomial multipliers, cyclic physical labels

Take λ_i for i∈R to be the E distinct E-th roots of unity. Other reserved coordinates take generic distinct values. The coordinate change
    m_{j,e} = sum_{i∈R} G_{j,i} λ_i^e,  e mod E,
is invertible (ordinary Vandermonde/Fourier), independently for every source vector. All exponent shifts below are cyclic modulo E. We may pick the subspace U_A after this change, as in §2.

Coalesce all high scalar labels formally to s=0 in the already normalized literal coefficient expression. This is not a claim of physical distinct points at that limit. Choose all ζ_l nonzero and P_j(0)≠0. For each used source donor j, select an integer u_j∈[0,n−1]. Choose its P_j proportional to
    N_*(u) + u (u^{u_j}+ε u^{n−1}).
For generic nonzero tiny ε this has degree n (if u_j=n−1 avoid ε=−1), and the nonzero constant N_*(0). Dividing by its leading coefficient to make it monic does not alter P_j(u)/P_j(0). If needed perturb the monic coefficients so all roots are simple and all physical scalar nodes of different groups disjoint and disjoint from the poles. Before that perturbation the true normalized J at s=0 equals u^{u_j}+ε u^{n−1}. Therefore at ε→0 its polynomial coefficients tend to the desired literal monomial u^{u_j}. At the simultaneous coalescent high limit the denominators P_j(0) and the moment pole denominators P_H(ζ_l) are nonzero. The final normalized coefficient minor is polynomial in the J coefficients and scalar X and rational with these nonzero denominators. A nonzero limit proves the nonzero minor on the dense genuine distinct-node open. We do not use a lower rank of a singular conormal chart at coalescence as though that were an actual tangent certificate.

Let L_h=h(n+1) be the number of genuine high labels. Give them integer exponents
    q_l=floor(l E/L_h) mod E, 0≤l<L_h.
They may repeat across different high labels and groups; such repetitions of X row exponents are legitimate independent scalar specialization, not identification of physical labels. On a single target H, with 0≤H<h and 0≤p≤n, assign label (H,p) the exponent q_{H+p h}. Set its true scalar X_{H,p,i}=λ_i^{q_{H+p h}} on R (zero on low reserve for this witness).

Every cyclic interval of ℓ positions in Z/E has floor(L_h ℓ/E) or ceil(L_h ℓ/E) labels counted with multiplicity. Indeed the count in an integer interval [x,x+ℓ) is ceil(L_h(x+ℓ)/E)−ceil(L_h x/E) with the periodically extended l sequence. Also the cyclic gaps between successive labels within a fixed H are at least floor(E/(n+1))≥P, including the wrap gap by periodic extension. Hence any cyclic interval of P positions contains AT MOST ONE label of each H. This is the exact reason the global matrix below respects shared B^* coefficients.

For degree k=0,...,P−1, the literal at a label exponent q equals
    sum_{j:u_j≤k≤u_j+d} B^*_{Hj} c_{k−u_j}
          m_{j,q+d+u_j−k}.
Shift the Fourier inputs separately for each donor by defining
    g_{j,i}=m_{j,i+d+u_j}, i mod E.
The actual row at label q, degree k has only entries B^*_{Hj} c_{k−u_j} in column g_{j,q−k}, for the donors with u_j≤k≤u_j+d. Thus the whole literal matrix separates by the cyclic time i=q−k. Every donor j has one unknown per time except the last active donor; choose U_A in these shifted Fourier coordinates to be a coordinate subspace on a selected subset S_A of size e_A. This can be prescribed by §2, even though unused active vectors depend linearly on its last coordinate. Those unused active vectors no longer enter the spare literal block.

## 4. Exact Hall allocation at every time

Let Θ=L_h P/E=hF/E. The number R_i of rows at time i is the label count in cyclic interval i+[0,P−1]; hence R_i∈{floor Θ,ceil Θ} and Σ_i R_i=hF.

If hF≤tE+e_A (desired literal row-full), then R_i≤t+1; choose S_A to contain all times with R_i=t+1. There are at most e_A such times (if Θ≤t no such time; if t<Θ<t+1 every other time has exactly t rows). If hF≥tE+e_A (desired column-full), then R_i≥t; choose S_A only among times with R_i≥t+1. There are at least e_A such times (if Θ≥t+1 all times qualify; otherwise each excess is 1). At equality the choices agree. Thus each independent time block has the same desired sign. Write a_i=1 if i∈S_A and 0 otherwise.

Designate t ordinary donor positions in {0,...,P−1}, with multiplicities
    D(k)=floor((k+1)t/P)−floor(kt/P).
For any interval of ℓ consecutive positions, the designated donor count is floor(tℓ/P) or ceil(tℓ/P). For each designated k_j choose u_j∈[0,n−1] such that [u_j,u_j+d] contains all the positions within distance one of k_j in {0,...,P−1}. This is possible because d≥2 and P−1=n+d−1; explicitly the allowed start interval intersects [max(0,min(P−1,k_j+1)−d), min(n−1,max(0,k_j−1))], a nonempty integer interval. Choose any similar designated position and u for the possible active donor. These choices are global, independent of time.

We prove matching in the subgraph using only nearest-neighbor relations between literal degree k and designated donor position k_j (distance≤1). All those entries have nonzero coefficient c_{k−u_j}. Each row has time i, degree k, high label q with q=i+k mod E; there may be multiple copies of one position, but within time i all such rows have DISTINCT high target indices H by §3. Therefore the nonzero entries in the time block use independent scalar variables B^*_{Hj} for distinct row and column pairs. A matching implies a nonzero determinant polynomial for the corresponding minor: the permutation monomials are distinct, and each product of c coefficients is nonzero.

Row-full Hall. Consider any subset of rows at time i. Take the occupied degree positions of that subset, expand them by distance one within [0,P−1], and split their union into maximal contiguous integer intervals. Each component has underlying original positions spanning an interval of length ℓ, possibly with gaps; its expanded interval has length at least ℓ+1 unless it is the entire range. In the proper case the subset has at most ceil(L_h ℓ/E)≤ceil((t+1)ℓ/P) rows, since R_i≤t+1 and indeed Θ≤t+e_A/E<t+1. The expanded component has at least floor(t(ℓ+1)/P) base donors. This is at least ceil((t+1)ℓ/P), since t/P≥3 and ℓ/P≤1 (the real arguments differ by t/P−ℓ/P≥2). In the case the original positions span the entire range or their expansion equals it, all t base donors are neighbors, enough unless the row subset has t+1 rows. In that last case it is the ENTIRE set of R_i rows and the active donor exists by allocation. Furthermore R_i=t+1 implies Θ>t and L_h/E>t/P≥3, so each individual degree position has at least one actual row; the active donor is adjacent. Sum over disjoint components (the exceptional full-range component is unique) proves Hall.

Column-full Hall. Consider any subset of ordinary and available active donor columns, take the distinct designated positions and perform the same expansion/composition. A component of underlying span ℓ has at most ceil(tℓ/P)+1 donors, counting at most one active. If expanded range is proper, it contains at least floor(L_h(ℓ+1)/E)≥floor(t(ℓ+1)/P) rows. This is at least ceil(tℓ/P)+1 using t/P≥3 (in fact the margin is larger). If expanded range is the entire interval, every R_i row is a neighbor, at least t+a_i by time allocation. Sum over components. Hall gives a matching of all columns.

This proof remains valid for time intervals crossing the cyclic origin: all label counts are the stated cyclic floor/ceil counts and the degree/position expansion is in the ordinary interval [0,P−1], not circular donor adjacency. Thus for each i the desired full rank is a nonempty polynomial open in the SAME actual coefficient array B^*_{Hj}; despite reuse across times the product of the finitely many nonzero determinant polynomials remains nonzero. No independently chosen per-time physical coefficients. The global literal rank is exactly min(hF,tE+e_A).

The specialized J coefficients, common GL for the active kernel, and scalar X witness produce a nonzero normalized combined rank minor. Their rank conditions are open: deform J away from monomial/coalescent to distinct actual nodes, use the joint dominance of moments and X, and choose finite τ with this minor nonzero. The previously proved low rank and reciprocal-stack dominance charts, and genuine nonzero factor conditions, are nonempty opens on the same irreducible physical parameter space; they can be imposed simultaneously. The spare polynomial still vanishes at the actual moment poles throughout the deformation. Hence the resulting rank is a true generic Segre tangent rank.

Finally
    zE−h w−hF
      =(b−h)(A c−r−n(a−2))−h(c−A c+r)−h(n+1)(a−2)
      =abc−r(a+b+c−2).
The exact normalized conormal reduction after low rows therefore has kernel dimension max(0,abc−r(a+b+c−2)); all preceding Schur steps have their literal physical rank. This is the asserted full expected tangent dimension with either sign.

## 5. Continuous near-half corollary, both exact critical ranks, all integer widths eventually

Fix a and n,A=a−n with n,A≥4. Let I be any compact interval of c/b slopes x with
    α=a x/(1+x)−n in (0,1/2),
    1+2/A < λ=(1−α)/α < (3+sqrt(5))/2 = β3.
There is a threshold depending ONLY on a and this compact interval such that for every positive integer pair b,c with c/b∈I and b beyond the threshold, the exact critical floor and ceil r of abc/(a+b+c−2) satisfy all finite hypotheses. No congruence or slope denominator condition.

Proof. Uniformly for both critical ranks, r/b=n+α+O(1/b), h/b=α+O(1/b), K/c=α+O(1/b), E/c=α+O(1/b), w/c=1−α+O(1/b). The strict λ lower bound is exactly the asymptotic reciprocal capacity gate 2K≤A f with f=c−2K. E,z grow linearly; their finite minimum gates hold. Both z_A/h and (z_A−1)/h tend uniformly to λ, and w/E tends to λ. Since 1<λ<β3 strictly, all width-three inequalities and dimension orders hold eventually.

It remains to check t≥3P, not simply appeal to an approximate rank. Let Δ=abc−r(a+b+c−2) so |Δ|<a+b+c−2, or Δ=0. Then
    z−h w/E=(hF+Δ)/E,
    t=z−ceil(h w/E)=floor((hF+Δ)/E).
As b grows, uniformly on I,
    t/P ≥ (n+1)(A−α)/(n+α)
             − a/[α(n+α)(a−2)] −1/(a−2) −o(1).
Indeed h/E→1/x=(A−α)/(n+α); (a+b+c−2)/E tends to (1+x)/(α x)=a/[α(n+α)]. We verify the displayed constant is strictly >3 throughout n,A≥4 and α∈[1/(1+β3),1/2]. For fixed n and α it increases as A increases (the first term grows strictly, the magnitudes of both negative terms decrease), so it suffices A=4. Multiply the inequality by n+α; subtract the right side and simplify:
    (n+2)(1−α) > 1/α + (n+α)/(n+4).
This difference increases with n≥4 because (1−α)−(4−α)/[(n+4)(n+5)]>0. For n=4, the difference as a function of α is concave (second derivative −2/α³<0), so check the two endpoints. At α=(5−sqrt(5))/10 it equals (9sqrt(5)−5)/80>0; at α=1/2 it equals 7/16>0. Thus a uniform strict margin exists at the fixed a,n. In particular t≥3P and positive eventually, guaranteeing z_A≤z. All finite gates follow.

The finite theorem now establishes both adjacent expected ranks (one rank if perfect); rank monotonicity of actual tangent spans then establishes every rank on the stated compact continuous slope interval. Lower ranks inherit independence by deleting actual independent tangent subspaces; higher ranks inherit fullness by appending actual marks. The result is not all a nor all slopes. In particular n≤3 or A≤3, λ≤1+2/A (the genuine three-moment raw stack capacity obstruction), and the interval endpoints are not included by this argument. It gives a continuous near-half interval with arbitrary rational/irrational slope limits, not only fixed rational rays. If sorting the two large dimensions is desired, use the literal permutation isomorphism of the Segre factors; do not extrapolate to parameters not satisfying the gates after permutation.


## 6. Exact dependency custody, after direct source readback

The inherited actual chart in §1 is the following frozen independently audited proof DAG:
- `AOP-2-GeneralLeftDensity-LowChunks-TypedAndRadoMultibase-NoHalfAxisGate.md` §1, exact common R and low supports/chunks for arbitrary n≥3, A≥2. Our n,A≥4 satisfies its stronger domain.
- `AOP-2-PairedPolynomial-GlobalScalarERows-ActualQuotientGrassmannDominance-And-ManyPoles.md` §§1–3, ALL X scalar coordinates jointly generic; right pole maps M_l jointly generic up to common output GL under (L−1)K≤A f. In particular the precise inherited h is [(u−λ_i)^(d+1)−(s−λ_i)^(d+1)]/(u−s), exactly the coefficients in §1.
- `AOP-2-ArbitraryFirstAxis-MixedDegree-GeneralQ-Actual-DividedDifference-HighTransfer.md`, physical ordered-pair N degree≤n−1, true high moment and aggregate repeated-node top-diagonal cancellation; `AOP-2-MixedDegree-Actual-PerTarget-Reserve-CommonQ-Leading-Separation.md` §3 for simultaneously adding low→low chunks without affecting the high derivative.
- `AOP-2-PairedPolynomial-ActualGlobal-LiteralWidthThree-Rank-And-ContinuousSlopeInterval.md` §§2–3,6, exact normalized J polynomial and actual limiting kernel dimension; the high J numerator has only P_j(s) and removable divided difference in the literal expression, even as all high scalar labels coalesce. Its fixed support and constrained incidence gates in §§3–5 are NOT consumed: this note replaces that entire high block rank witness by the cyclic construction.
- Pinned width-three theorem exact source and gate from preceding note §6 and `AOP-2-MixedIntegerDensity-ActualRelativeRadialTransfer-WidthThreeBridge.md` §1. Primary proof at the-omega-institute/trureturing f5a925080b2b5ea21072ebddf2b08b5323cb09dc, D5/S3/Quantum/TensorNetworks/BridgeGraph/QuantumMaxFlowMinCut.lean and QuantumMaxFlowBound.lean, sorted dimensions and sum-square inequalities as stated. We use it twice, with last target dimension w (not Q=w+F), and z=z_A or z_A−1. No additional external assumption. Independent audit of these inherited components was already completed; the present new cyclic rank proof awaits independent audit.

For clarity the actual high coefficient N_{Hj} in §1 is Σ_l B^l_{Hj} P_j(ζ_l) P_H(ζ_l) ℓ_l + τ B^*_{Hj} N_* where ℓ_l are degree-two Lagrange interpolation polys. This is exactly the prior physical normalization and places no constraint on B^* since N_* vanishes at every ζ_l. Because P_H(ζ_l) stays nonzero at high coalescence, the arbitrary moment B_l remain definable there. The inactive moment B zero and earlier active spare B zero are exact chosen coefficients, not limiting assumptions. The limiting kernel dimension is the true conormal upper bound by the previously audited formal-series or Grassmannian argument, including aggregate first-order diagonal cancellation in the high moment equations.