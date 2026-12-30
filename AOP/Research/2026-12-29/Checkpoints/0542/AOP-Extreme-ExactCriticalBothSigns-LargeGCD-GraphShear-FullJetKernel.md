# Exact extreme rank for local period width squared small relative B: full-jet kernel and actual graph shear

30 December 2026 JST. **New mathematical theorem candidate for independent audit.** Rank completion of prior actual graph shear in a new reduced-period regime, including W≪t. Uses actual graph-bank/kernel pure span, genuine ordinary projected LOWER theorem, and exact Cauchy marker full-rank. No upper dependency, adaptive reserve one-mark pairing, arbitrary normals, or full AOP claim. Dependencies:
- AOP-ActualGraphBank-Shear-MarkerKernel-To-ProjectedReserveCoker.md SHA256 b73abd046b036b4345fbea058740a481cda1200749033fa7c12ffe822364e772 (physical pure span and derivative PASS PARTIAL; previous rank unproved);
- AOP-ActualGraphBank-ProjectedReserve-PureSpan-ExactMixedRankDecomposition.md SHA256 1e1d7eaa28c544ca44b7af379154fa668bad931f624fd3f1fc380e7f666dd74e;
- AOP-GenericCauchyMarkerTensorSubspaceRank-WronskiIncidence-BothSigns-20261230.md SHA256 95ba3ec06bda21b0f86ebc6cd1b172190e6cc40a50ac35d216c8e6f23b6818d6;
- genuine ordinary projected min-M raw lower theorem at strict balanced sizes, e.g. fixed M≥161 accepted independent lower.

## 1. Exact eventual scope

Actual physical Y product ≥2 nontrivial factors, vector W (may grow or fixed), projective D≥M FIXED M with actual ordinary lower theorem. Actual B dim b→∞, D=o b. S=D+b−1,N=Wb,p=N−q. Assume x=q/S in fixed compact [x_min,x_max] contained (1,M/2), uniform strict gate inf x(1−x/M)>1. E.g. q/S∈[k,k+1] fixed k≥2, choose M>2(k+1) and ≥161. Set
 g=gcd(q,S), d0=S/g, n0=q/g.
Assume d0→∞, d0²=o(b).
Claim both actual adjacent widths d=floor/ceil(pS/q) have exact expected tangent rank min(Nd,p(S+d)), hence all true appended widths at fixed p. No t=oD or t=oW required, d0 may≫W. This means gcd(q,S)≫sqrt(b). Bounded d0 and W→∞ earlier period theorem separate. No growing k, gcd-small, whole AOP or Lean claim.

## 2. Uniform full-jet property of near-square Cauchy marker kernel

Standalone: marker ambient U dim m, M fixed modes Lα generic equal dim L; xi=M L/m in compact x-range above (or small neighborhood still strict gate). Local n owner variables, last width d', n/d'→xi uniform, d'→∞, d'^2=o(m). Marker domain m n, target M L d'. Assume source surplus Δ_m=m n−M L d'≥0 and Δ_m=O(d').
Graph-marker direction U=B0⊕J, mode output before L restriction
 Xα(r)=Σ_i (a_iα u_{i,B0},c_iα u_{i,J})⊗z_i.
True marker map Φ generic onto by accepted Cauchy theorem (specialize c=a). Stronger claim: for EVERY nonzero r in ker Φ and EACH α, Xα(r) in Lα^⊥⊗C^{d'} has full last rank d', i.e. associated map U*→last space onto. This is actual uniform kernel property, not arbitrary general position of matrices.

Specialize c=a, z_i=(1,t_i,...,t_i^{d'−1}), a_iα=(t_i−uα)^(-d'), distinct nodes/poles. For actual nonzero marker kernel r with vectors v_i∈U, define rational vector J(t)=Σ_i v_i/(t−t_i), numerator G(t)=Q(t)J(t), Q=prod(t−t_i), G vector polynomial degree<n, nonzero iff tuple nonzero. Marker condition Xα∈Lα⊥⊗last is equivalent to order-d' jet of G at uα in Kα=Lα⊥ dimension m−L: functions t_i^j/(t_i−uα)^d' (j<d') span reciprocal powers (t_i−uα)^(-v) v1..d' by binomial triangular transform; these are actual derivatives of J up to scalar. Multiplying Q (unit at poles) preserves vector coefficient span/rank and jet subspace. Thus rank Xα exactly jet image rank of G.

Let G coefficient rank r0≤min(m,n). Suppose 1≤r0≤n−1. For each α actual jet rank uα, average u, theta=u/r0, variance Omega=Σ(uα−u)^2/r0≥0. Let z=L/m, y=1−z, h0=M z d'=xi d', BΔ=n−h0=Δ_m/m=O(d'/m)=o(1), A=M theta(1−theta)−1.
Actual Wronski row-space necessary dimension bound:
 Σ(r0−uα)(d'−uα)≤r0(n−r0).
(Exact prior finite Wronski map and root multiplicity proof, arbitrary row space.)
Generic image-space Schubert necessary bound for jets inside Kα:
 Σ uα(L−r0+uα)≤r0(m−r0).
(Elementary Grassmann incidence as prior, codim clipped0 if formula negative remains necessary; independent generic Kα.)
Expand quadratics exactly, divide r0:
 M d'(y−theta) ≤ r0 A+BΔ−Omega,
 M L theta−m ≤ r0 A−Omega.
Let theta0=1/(M z)=1/xi. Image inequality implies theta≤theta0+O(d'/m) uniformly since r0≤n=O(d'), A≤M/4, M L=m xi bounded xi>1.
Define f(theta)=M d'(y−theta)−r0[M theta(1−theta)−1].
At theta0,
 M d'(y−theta0)=h0 A(theta0), hence f(theta0)=(h0−r0)A(theta0).
Here h0−r0≥1−BΔ, and A(theta0)=(M z(1−z)−1)/(M z²)>c0>0 by uniform strict gate. Thus f(theta0) bounded below positive.
For theta≤theta0, derivative f'=-M[d'+r0(1−2theta)] strictly negative eventually: if theta0≤1/2 obvious; otherwise d'−n(2theta0−1)=d'−(xi d'+o(1))(2/xi−1)=(xi−1)d'+o(1)>0. For theta>theta0, possible only O(d'/m) difference, and |f'|≤M(d'+n)=O(d'), so f(theta)≥f(theta0)−O(d'^2/m), bounded positive. But row inequality f(theta)≤BΔ−Omega≤BΔ=o(1), contradiction.
Thus generic Lα no nonzero G of rank r0≤n−1. Every nonzero kernel G has rank n (since m≫n), entire polynomial coefficient row span Pol_<n>. Each order-d' jet rank d' (n≥d'), hence Xα full last rank.
Uniform property is Zariski open: failure exists nonzero projective kernel tuple with rank Xα<d'; projective incidence closed over parameter charts, projection proper, finite α. Marker onto also open. Cauchy specialization c=a witnesses nonempty; therefore generic independent a,c,Z,L exhibit SAME uniform property. Actual graph-bank owner coefficients a_i=g(y_i), c_i=m(b_i) generic independent as prior, simultaneously with generic projected ordinary rank. No assumption fixed arbitrary Z or adaptive arbitrary kernels.

## 3. Exact local shear transfer in d'^2=o(b) regime

Take local n active labels, other p−n original labels simple entire local last fibers, actual last width d'→∞, d'^2=o b, n/d' uniformly close x. Define local global surplus Δ=n S−q d' same sign as chosen global total, |Δ|≤q=O(b) (tail §4), zero on perfect blocks.

Choose projected reserve p1=n+ell, M≤ell<2M with p1≡−q modM. Reserve
 b1=ceil[p1(d'+M−2)/(M d'−p1)], S1=M+b1−2.
Then b1≈[x/(M−x)]d'=O(d'), b1,d'→∞, b1≥M+1, b1≤b−1 eventually, strict balanced projected min M (ratio reciprocal (M−x)/x<M−1 for x>1). Projected ALL p1 ordinary independent by genuine lower theorem. Delete ell full owner arms keeping their simple fibers ⇒ true projected mixed independent. q1=M b1−p1, reserve coker
 δ_res=q1 d'−n S1=λ+ell S1>0, with 0≤λ=(M d'−p1)(b1−b1*)<M d' ordinary ceil slack. Thus δ_res=O_M(d'). p1 projected pure radials independent. Align M INACTIVE generic simple labels to actual projected diagonal anchors.
 
Actual graph bank and shear exact scope as prior: generic finite core projection [g,h] of D+1 forms, H=D+1−M≥1, actual B=B0⊕A_M⊕R (B1=A⊕R dim b1, physical free reserve R dim b1−M≥1, B0 actual b−b1). m=dim U=b−b1+H=S−S1∼b. q0=q−q1=M L positive integral by p1 congruence, q0/m→x because q1=O(d')=o b, hence 1≤L<m and strict marker gate. Actual generic projected active core a_i, B1 b_i, c_i their A coords; a,c independent after anchors, actual finite unramified lifts, full P pure span. True marker excess Δ_m=n m−q0 d'=Δ+δ_res. 
 
If Δ_m≤0 then marker and residual maps both independent, no coupling needed (global local Δ≤−δ_res).
If 0<Δ_m=O(d') (including all subabundant Δ≤0 with Δ_m>0, and perfect Δ=0), marker kernel K dimension Δ_m, uniform full Xα last rank §2.
If tail Δ≥0 large (Δ_m−δ_res=Δ up to q), choose generic ANALYTICAL extensions L'_α⊃Lα of equal dimension L+j, j=floor(Δ/(M d')). Then remaining marker kernel dimension
 δ'=Δ_m−M j d'∈[δ_res,δ_res+M d')
is O(d'). Since j=O(b/d')=o(m), L+j<m, strict gate stays. These additional mode equations define subspace K' of original actual K, not modifications to actual P or bank. Generic nested L,L' flags give both onto ranks and full Xα property for every nonzero relation in K' by §2 for enlarged mode. Nonempty simultaneous opens: c=a Cauchy specialization, generic flag subspaces with enlarged L' generic, original L generic; then actual independent generic a,c,z. Only need K'≥δ_res image to coker for onto. This handles tail Δ not O(d') without false full-jet claim for huge original K.

### 3a. Actual reserve conormal free-R restriction injective

Reserve coker dual H_res⊂F1⊗Dlast* annihilates all actual projected p1 radial full last fibers. For nonzero element H, if every restriction Hα=H|_{eα⊗R} were zero, H supported only on G⊗A (M×M) on base side. But generic projected active pairs' A projections a_i⊗c_i span G⊗A, since n≈x d'→∞, n≥M² and each pair arbitrary generic in C^M×C^M (A coordinate projection surj; after inactive anchors still generic). This is an ordinary polynomial rank open, witnessed by all standard coordinate pair products. Their full last fibers annihilated by H ⇒ H=0 contradiction. Thus for every nonzero H some actual Hα:R→Dlast* nonzero. No assumption generic conormal orientation; exact projected radial annihilation and actual pair span.

### 3b. Actual shear 1-generic condition now TRUE

Use arbitrary true graph shears Tα:U→R (previous note exact pure span, all dimension gates just checked), differential transfer scalar
 <H, Theta_T(r)>=Σα <Hα,(Tα⊗id)Xα(r)>.
For every nonzero r in K (small surplus) or K' (large onto tail), each Xα:U*→Dlast onto by §2. For any nonzero H, some Hα:Dlast→R* nonzero (§3a). Composition Hα∘Xα nonzero because Xα onto. Hence can choose Tα with nonzero corresponding scalar contraction and all other T=0. This proves actual 1-generic matrix-space condition for all nonzero pairs on SAME actual common tuple, no adaptive V or rank-only assumption. Generic full rank of transfer min(source dim,δ_res) by projective incidence: fixed nonzero r, attainable functionals T→H_res* onto since no annihilator; bad T annihilating r codim δ_res; projective r dim source−1<δ_res if source≤δ_res. Dual argument if source≥δ_res. For K' source≥δ_res gives onto from original K. Actual Tα arbitrary linear maps into physical R, prior pure lift graph span guarantees actual F0+F1^T bank codim exactly q and p independent real pure radial labels (over C). Thus actual block triangular elimination full expected reduced rank, not merely abstract transfer.
 
All required generic properties intersect: genuine projected ordinary p1 lower (then mixed deletion), generic true projected radials incl inactive anchors, actual a,c independent coordinate projection, marker rank/full-jet open witnessed in abstract scalar array then pulled back dominant from projected active tuple, and generic span a_i⊗c_i. Actual scalar eval array specialization c=a used only to witness nonempty rank open, not imposed physical tie. Choose actual generic projections/core finite reduced fibers, pure graph bank P span; extend active independent projected lifts to p actual pure labels, rest local simple. This is same actual intrinsic rank problem.

## 4. Exact both adjacent width partition and local tail

d0=S/g,n0=q/g. Write p=J n0+r,0≤r<n0. J≥1 eventually (p/q>1 given W≥2D≥2M,x<M/2,D=o b). For d=floor/ceil(pS/q),
 d=J d0+floor/ceil(r d0/n0).
If r=0 take J exact local blocks n0 owners,d0 width. If r>0 merge remainder with ONE full block: J−1 exact and final n=n0+r,d'=d0+floor/ceil(r d0/n0), d'∈[d0,2d0], n/d'→x uniformly, d'^2=o b, final Δ=n S−q d' same sign as total (nonnegative floor, nonpositive ceil), |Δ|<q. Good if floor remainder0. Thus §3 applies all local blocks, perfect neutral and final same global sign. 
Partition actual p active owner label identities among these disjoint actual last coordinate subspaces. Each local witness p original radial labels with local n active full tangent in its own subspace, others simple entire local last-axis fibers. True intrinsic local rank opens on unrestricted actual p base pure tuple and separate active last vectors nonempty; intersect finite all blocks, no shared target/source transfer compatibility needed. Independent actual p radial fibers globally rank p d; reduced spans in disjoint last subspaces add, all local signs same or perfect. Hence expected min(Nd,p(S+d)) true both adjacent widths. Projection to smaller actual last dimensions preserves onto; embedding in larger actual last dimensions adds p independent radial slabs, preserves independence. All fixed-p widths exact.

## 5. Explicit remaining regime

This completes new *candidate* exact reduced-width-square regime d0→∞,d0²=o b, fixed x, physical D≥M ≤actual projected lower theorem range, D=o b. Even W≪t allowed. If gcd small e.g.1, d0≈b, full-jet argument fails (m not≫d'^2), no claim. If t small previous independent t=oW or 3000t≤W works. No adjacency rounding inference between ranks (each q checked), no all AOP, no Lean. Actual projected upper not needed; prior ordinary lower exact under strict sorted sizes only. Independent audit required of full-jet row/image necessity, derivative sign, openness, actual same-parameter Hα nonzero, tail analytical extension, and viable physical dimensions.
