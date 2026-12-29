# Universal no-width double-occupancy rank theorem: all remainders, every fixed positive aspect ray in factor count ≥4
30 December 2026 JST. New independent extension by literature-audit lane, using the exact universal-irreducible-hyperplane argument AOP-Unequal-NoWidth-UniversalHyperplane-CokerMotion.md (four-factor lane, independently checked below) and accepted maximum-rank motion geometry. This removes the original H≤d−H condition by changing actual last-coordinate occupancy and *not* trying to repair the deficient old grouping. No factoriality, section codimension/width/product conditions, residue congruences or individual format sweeps. All actual factor vectors and tangents. Mathematical proof awaiting independent audit by originating four-factor lane/root; not a Lean result or complete AOP theorem.

## 1. Main exact mixed theorem
Let V be the genuine tensor product of m≥3 factors of vector dims a_i≥2, N=∏a_i,S=Σ(a_i−1), a_min=min a_i, B=a_min+N/a_min−2. Let p generic pure base marks of which A≤p are active actual base reduced tangent owners, last vector dimension d≥1. Assume p<N, write
```
A=kd+H, 0≤H<d, q=N−p=kS+σ, 1≤σ<S.
```
Suppose
* k≥2S−σ−1;
* k+2 generic ordinary affine tangent spaces in the genuine base V independent;
* (k+2)S≤N−(2k+2);
* p>B.

Then actual mixed rank is **min(Nd,pd+AS)** for EVERY H, no remainder condition. If H=0, just use k marks per last basis slice. If H>0, take H′=ceil(H/2) high slices, with excess v_h=2 in floor(H/2) slices and one excess v_h=1 if H odd, and L′=d−H′ low slices. High occupancy k+v_h, low k. These are actual owner counts: Σv_h=H, total A. Since H<d, H′≤floor(d/2)≤L′. For each present v=1 or2 define
```
κ_v=vS−σ, K_number=k+v−1, T_v=2k+v.
```
The more precise sufficient hypotheses for each present v are k+v−1≥κ_v, base k+v tangent independence, (k+v)S≤N−T_v, p>B, implied by stated uniform gates. (If only v1 occurs weaker original gates suffice.) For any actual positive occupancies of this sort with number of high slices≤number low, the following proof works; double occupancy is the universal simple choice. All low slices have equal k occupancy, but high excesses need not agree.

## 2. Universal hyperplane pair incidence for nonuniform high degree
Fix one prospective high group k+v and one low group k, T_v distinct actual active owners (present groups ensure A≥T_v). Choose generic initial T_v independent pure labels. Quotient their radials to W0, dim N−T_v. High reduced tangent spaces A_i for i=0,…,k+v−1 are direct of dim S and low sum C0 dim kS; every C0+A_i direct. Indeed assumed base k+v true affine tangent independence, then add remaining k generic pure radials independently before quotient possible by (k+v)S≤N−T_v and actual pure products span V. Similarly for low plus one high use k+1 independent tangent marks and other T_v−(k+1) radials (same bound). Finite rank opens intersect on actual product parameter space, also generic full-spark initial mark projections to all proper nonempty factor subsets, since each required projected list ≤ambient dim has coordinate product witness.

Set n=p−T_v, F=C0^ann⊂W0*, viewed as actual multilinear forms on V, D=dimF=N−T_v−kS=n+σ. For n additional generic unrestricted actual marks, the first n−κ_v≥0 (since p−κ_v≥T_v is equivalent penult room) yield W_pen dim (k+v)S with high direct sum still injected and now filling W_pen; C0 and each A_i still inject. The last κ_v generic pure marks form independent K in W_pen, final quotient Q dim q=kS+σ. High sums fill Q, each A_i injects (q≥S), C0 injects (q≥kS), each C0+A_i fills Q (k+1)S>q. These are finite actual pure-point rank opens: fixed relevant subspaces gain one dimension per generic additional pure point until ambient by true spanning; they impose no arbitrary subspace specialization. Full spark of all p proper projection lists attained by successive actual generic marks avoiding the proper projected spans of every earlier subset below ambient, from initial T_v full spark. In final Q the actual high tangent relation space is K (via original high direct decomposition in W_pen), dimension κ_v. Low dual coker F' consists of forms in F vanishing at all n new pure vectors, dim σ. Nonzero f∈F' restricts nontrivially to every A_i since otherwise annihilates C0+A_i=Q. Thus on ker f in W_pen the scalar component evaluation
```
ψ_f(v)=(f(v_0),…,f(v_(k+v−2)))∈C^(k+v−1),  v=Σ_i v_i,
```
omitting final component, is onto: choose v_i within each A_i for prescribed scalars and last negative sum. Compose original quotient ker f⊂V still onto. On K this is exactly the true block evaluation by moving high label i actual last vector toward low unit coordinate: λ_i produce Σλ_i f(v_i), subtract λ_last due sum zero. No independent entry assumptions.

All nonzero f∈F' on generic p marks irreducible as multilinear polynomials. Otherwise factor multihomogeneously into complementary nonempty factor subsets I,J (each degree≤1 per group, polynomial domain, compare highest/lowest). Vanishes on all p pure labels ⇒ each factor-projected label annihilates one of two forms, full spark gives at most (N_I−1)+(N_J−1)≤B by convex x+N/x on [a_min,N/a_min]. Contrad p>B. For each irreducible f, its genuine pure projective zero section Y_f dimension S−1 irreducible: integral affine hypersurface in factor coordinates, nonzero-factor open dense (omitted any factor-zero locus codim ≥2 ambient). True pure vectors on Y_f span ker f, by Nullstellensatz and multidegree forcing every vanishing multilinear polynomial scalar multiple f. No factoriality/width condition.

Prove uniform on generic actual p tuple for every a≥1:
```
dim{[f]∈P(F'):dim ker(ψ_f|K)≥a} ≤ σ−1−a.      (★)
```
Fix initial T_v as above. Consider incidence of projective f∈P(F) irreducible and n additional actual points on Y_f, restricted to rank/full-spark opens. Every f on generic final tuple belongs here by irreducibility. Fix f and first n−κ_v actual Y_f points in penult rank chart (choices dim≤(n−κ_v)(S−1)). If any f|A_i zero no eligible subsequent tuples by final C0+A_i fill; else ψ_f onto. For any already chosen j<κ_v last points, their ψ_f span rank≤j<κ_v≤k+v−1. A next point causing rank nonincrease has image in that proper span, a proper closed subset of irreducible Y_f since Y_f spans ker f and ψ_f onto. Fiber dim≤S−2. Stratify by sequence of rank gains/nonincreases. Defect≥a implies ≥a nonincreases among κ_v selections, last tuple dimension≤κ_v(S−1)−a. Uniform fixed-f incidence, no generic assumed independent constrained Y points beyond these true dimension bounds. Vary f projective dim D−1=n+σ−1, joint dim≤D−1+n(S−1)−a=nS+σ−1−a. Actual unrestricted n point parameter space irreducible dimension nS, generic fiber dimension proves (★), empty if negative. All a in finite range meet common opens and K is independent so actual relation-map defect equals this rank count. To pass beyond fixed initial T_v, on final actual mark rank chart use local true K and F' bases, closed determinantal incidence in projective low-dual bundle; proper projection gives upper-semicontinuous fiber dimensions. Fixed-initial plus generic later witness nonempty, hence open on unrestricted actual p product. For every specific high/low pair of same v type permute labels; finite common opens including both v types. Affine cone of nonzero f with defect≥a thus has dimension≤σ−a. This is exactly universal-hyperplane source proof, with the actual two sizes accounted.

## 3. Actual max-rank motion for heterogeneous high relation dimensions
At actual last-basis specialization, high slice fills Q with true relation K_h of dimension κ_h=v_h S−σ, low slice injects kS with true cokernel C_l dimσ. All p radial fibers fixed. Moving each high mark toward each low last coordinate gives linear matrix space M⊂Hom(U,C) with U=⊕_h K_h, C=⊕_l C_l; independent physical coefficient variations of each block M_lh, no inside-block generic entries. Let K_tot=Σκ_h=HS−H′σ, Cdim=L′σ. If max transfer rank deficient, constant max-rank open in irreducible full actual mark×motion affine chart has positive kernel and dual cokernel u,v with u−v=K_tot−L′σ.

**Only low-group symmetry is needed**, critical since heterogeneous high groups are not permutable. At least one low projection of positive cokernel nonzero; permutations of the identical k-owner low groups, their last axes and physical motion coordinates preserve joint parameter construction/max rank, so each low projection nonzero is nonempty open. Intersect all with pair rank opens. Fix actual generic base tuple there; maximum in its affine linear transfer space is the same global max, else contradiction. Its constant-rank open nonempty, low projection property open, coker vector bundle smooth irreducible. We make NO assertion that kernel projects nonzero to every high component or that high groups with differing occupancy can be permuted. At least one projection nonzero simply because u>0.

For any rank-max A0, any B∈M, kernel x and dual cokernel f, fBx=0 by derivative of identically-zero Schur complement of A0+tB. Independent physical block variables give f_l B_lh x_h=0 for every pair. On fixed-base coker bundle choose generic (A0,f), all f_l≠0 from projection open, and each pair evaluation rank maximal over bundle (finite nonempty opens). Put a_l=max_h defect(ψ_{f_l}|K_h), a=min_l a_l. At this chosen A0 select some nonzero kernel x; at least one h0 has x_h0≠0. For EVERY nonzero f_l, pair obstruction puts x_h0 in ker ψ_{f_l}|K_h0. Hence a_l≥1 for every l, so a≥1. This is enough; no need defect positive for every h.

For each l choose high h attaining its a_l. Because evaluation rank maximal on irreducible bundle, neighboring f projected into that low dual remains in fixed-base defect≥a_l cone of dimension≤σ−a_l by (★). Thus actual local evaluation image dim≤Σ_l(σ−a_l)≤L′(σ−a). This bounds image dimension, not tangent-space dimension of possibly singular rank loci.

Differentiate genuine constant-rank bundle eq f A0=0: δf A0=−f B for arbitrary allowed B; local coker triviality gives lifts, vertical directions all v coker. Choose l0 attaining a and vary each high block independently into that low. Their output fB spans disjoint high dual summands, dimension Σ_h rank ψ_{f_l0}|K_h≥Σκ_h−H′ a=K_tot−H′a. Hence evaluation differential rank≥v+K_tot−H′a, bounded above by actual local image dimension (smooth char0 bundle, nonzero analytic minor rank theorem). Combine:
```
v+K_tot−H′a ≤ L′(σ−a)
u−v=K_tot−L′σ
⇒ u ≤ a(H′−L′) ≤0
```
contrad u>0. Thus true physical transfer full min(K_tot,L′σ), both signs. Choose actual last-motion coefficients attaining maximal minor. Schur derivative of literal full tangent matrix gives true rank gain at nonzero perturbation, with marks remain nonzero, radial fibers fixed. Original reduced basis rank =H′q+L′kS; adding gain min(K_tot,L′σ) reaches min(dq,AS), since K_tot=Σ(k+v_h)S−H′q and L′σ=dq−(H′q+L′kS). Add p d radial gives desired min(Nd,pd+AS).

## 4. Explicit broad ordinary all-rank gate (known-base far-rank only)
For any genuine format (a_1,…,a_m,d), m≥3, take chosen last d≥3, N,S,B as above. Define X=N/(S+d) and G=N(d−1)/[(S+1)(S+d)]. S≥3. Sufficient explicit arithmetic:
```
X ≥ 2S,
dX > B+1,
G ≥ S+3+1/d.
```
Then every integer secant rank expected, not just one remainder. Proof: for either adjacent critical integer r floor/ceil(Nd/(S+d)), set p=A=r,k=floor(r/d),H=r−kd, q=N−r. k≥2S (since dX≥2Sd), p>B, and k≤X+1/d. p<N since N−dX=S X≥2S²>1. Base affine dimension S+1, base expected rank N/(S+1); by primary Blomenhofer–Casarotti arXiv:2312.12335v2 Cor3.5 (independently read p5), actual r′ independent whenever r′≤N/(S+1)−(S+1). Here N/(S+1)−(k+2)≥G−2−1/d≥S+1. Thus genuine k+2 base independence without relying on AOP critical. Room:
```
N−(k+2)S−(2k+2)
≥ N(d−2)/(S+d)−(S+2)/d−2S−2
= G(S+1)(d−2)/(d−1)−(S+2)/d−2S−2
≥ (S+3)(S+1)/2−(S+2)/3−2S−2
= (3S²−2S−7)/6 >0  (S≥3).
```
If q=kS+σ with 1≤σ<S apply above all-remainder theorem. If q≤kS or q≥(k+1)S, original k/k+1 grouping suffices: true generic reduced sum of g=k or k+1 occupancy has dim min(q,gS) by base affine tangent independence and adding p−g genuine pure radial lines to its tangent span independently until fills. Finite group opens meet; all groups have compatible rank sign, each basis slice maximal, sum maximal. Boundaries σ0,S included. Both actual critical ranks hence every rank by actual subsets and extensions. This is an explicit gate for arbitrary shapes, no minimum-dimension-only or extremely unbalanced all-rank claim. In formats outside this gate use other known sources; no inferred defects.

## 5. Every fixed positive integral aspect ray with arbitrary factor count ≥4
Fix any m+1≥4 positive integer ratios w_1,…,w_m,w_d. For every sufficiently large integer n, dimensions a_i=n w_i,d=n w_d. Then every secant has expected dimension. Indeed N=(∏w_i)n^m, S=(Σw_i)n−m, d linear, a_min linear, B=O(n^{m−1}) (m≥3). X=N/(S+d)=Θ(n^{m−1})≫2S, dX=Θ(n^m)>B+1, G=N(d−1)/[(S+1)(S+d)]=Θ(n^{m−1})≫S+3+1/d. Actual three explicit gates eventually hold. No congruence or special residue, both criticals for ALL sufficiently large n, arbitrary ratios and any fixed count≥4. Positive rational ratios follow by a common denominator. This is a general fixed-aspect asymptotic exact-rank theorem, not merely approximate far-rank deficit bound, and not a claim of novelty against as-yet uncatalogued literature. It does NOT prove all changing aspect or bounded-axis cases (e.g. arbitrary dimension while others fixed, extremely skew depending on n), nor total factor count3, nor all AOP globally. It uses only established BC far rank for actual base and actual no-width hyperplane/cokernel geometry.

## Independent verification of original no-width source
Original AOP-Unequal-NoWidth-UniversalHyperplane-CokerMotion.md independently checked all sections: v1 exactly §2 with κ=S−σ,k≥κ,T=2k+1,D=n+σ. Full p full-spark excludes every reducible f in low-coker, not only generic f. For fixed f, proper dependent-event ≤S−2 and uniform incidence nS+σ−1−a correct; proper projective fiber semicontinuity connects actual full mark open; coker image/differential proof correct when all high same type. Its weaker H≤L exact proof and equal-four illustrative residues consistent but superseded under stronger k+2 gates. The new proof above handles heterogeneous highs and relies only on one nonzero high kernel projection (because max_h defect is the used statistic); low-only permutations sufficient. No assumption of interchangeable differently-sized high groups.
