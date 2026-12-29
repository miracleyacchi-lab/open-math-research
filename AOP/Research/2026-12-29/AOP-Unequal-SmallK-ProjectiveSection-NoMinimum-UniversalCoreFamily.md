# Small-k actual pair separation without minimum-factor width: projective complete intersection and universal core family
30 December 2026 JST. New strengthening of AOP-Unequal-Intermediate-SmallK-UnavoidableDefect-KernelMotion.md (root independent PASS). Only changes the sufficient hypothesis for genuine pair common-kernel separation; all actual universal-hyperplane defect and primal kernel motion inequalities remain exact. No factorial theorem, affine factor-coordinate zero-boundary regularity, or lower bound on individual a_i beyond ≥2. Proof awaiting secondary independent review, not Lean/general AOP.

## 1. Sharper arbitrary-codimension true Segre span bound
Let X genuine product of projective factors with vector dimensions a_i≥2, affine ambient N=∏a_i, projective dim S=Σ(a_i−1). For any nonempty integral projective subvariety Z⊂X of codim c (0≤c≤S), its affine Segre span satisfies
```
dim span_aff(Z) ≥ F(c)
 F(c)= min_{0≤c_i≤a_i−1 integers, Σc_i=c} ∏(a_i−c_i)
     ≥ N/2^c.
```
Induction on factors: project away first factor; image Z′ integral, codim c′ in other product. Generic fiber dim = a_1−1−(c−c′) by dimension theorem, with 0≤c−c′≤a_1−1 and 0≤c′≤sum remaining dims. On dense open of Z′, each fiber spans affine dim≥a_1−(c−c′) in first factor. By induction choose at least F_rest(c′) independent actual projected pure products from that generic open (dense has same linear span as whole image). For each choose a_1−(c−c′) independent actual fiber vectors. Genuine tensors independent across different independent other-factor products (dual functionals separate), so span at least (a_1−c+c′)F_rest(c′)≥F(c). Single-factor case immediate dimension+1. For any integer c_i allowed, a_i−c_i≥a_i/2^c_i since each one-unit decrease of dimension while staying ≥1 reduces by factor≥1/2; multiply. Unlike previous product(a_i−c) bound this works for c≥a_min and all small factors; no generic position or rank input.

## 2. Integral projective σ-section spans true annihilator, without factor-zero issue
Fix genuine initial T=2k+1 high/low tuple as in small-k theorem, W0 quotient their actual radials, high A_i direct dimS, each low C0+A_i direct, F=C0^ann inside W0* dimension D=N−T−kS, viewed as actual multilinear sections of Segre polarization H=O_X(1,...,1). 1≤σ<S. Suppose projective base locus Z of F codim≥σ+2; sufficient explicit condition
```
F(σ+1)>N−D, alternatively N/2^(σ+1)>N−D.
```
Indeed any codim≤σ+1 component spans ≥F(σ+1) (dimension nonincreasing in c; can allocate additional cut to unused factor dims) or ≥N/2^(σ+1), contradiction to lying in ambient linear annihilator of F dim N−D.

Choose σ generic f_i∈F with each restriction F_*|A_i onto C^σ, possible by F|A_i onto from actual pair rank. Let Y⊂X be their **projective scheme** zero section. Outside base, incidence with σ vanishing factors is vector bundle over smooth irreducible X\Z, smooth total. Dominant onto parameter F^σ: common zero locus of σ projective hyperplanes on X has dimension≥S−σ, whereas Z ≤S−σ−2. Generic smoothness over characteristic0 gives smooth outside-base intersection dimension S−σ, actual parameter open. Every irreducible component of Y has codim≤σ in smooth X by Krull height theorem for σ local generators; none can be contained in base codim≥σ+2. Thus Y is pure dimension S−σ, local complete intersection: at every point its σ generating local equations have height σ in regular local X, a regular sequence by CM. Hence Y S2, and regular at all codim≤1 points since possible singular locus lies in Z of codim≥2 inside Y. Serre normality, including generic reducedness, and geometric char0 smooth outside base. We do NOT require any property of the affine multigraded factor coordinate ring at factor-zero strata.

Connectedness and linear span by exact Segre Koszul cohomology. On X=∏P^(a_i−1), for every integer j≥1, O_X(−jH)=⊠ O_{P^(a_i−1)}(−j) has no cohomology except possibly in degree S: each projective factor negative line bundle has H0=0 and all intermediate H vanish, only possible top, and Künneth. If any factor top vanishes then all vanish. Koszul resolution of O_Y using f_i has terms O_X(−jH) in degree−j for 0≤j≤σ; degree0 term O_X. Its hypercohomology H^0 = H^0(O_X)=C: all negative terms have total cohomology degree S−j≥S−σ≥1, so no degree0/−1 contributions; O_X degree0 column no outgoing positive-column differential and survives. Equivalently successive exact sequences via the same vanishing. Thus Y connected (nonempty). A normal Noetherian scheme has disjoint open-and-closed integral components; connected implies integral. Therefore actual pure points on Y form one irreducible projective family.

Koszul resolution of I_{Y/X}(H) has term at degree0 the σ copies of O_X (mapped to ideal by f_i) and earlier terms O_X((1−j)H) at degree−(j−1), j≥2. Their possible cohomology top total S−j+1≥S−σ+1≥2, hence H^0(I_Y(H)) exactly the C-span of f_i (no new sections or hidden higher-degree relations). Since Y reduced integral, a linear form on ambient V vanishes on all its pure products iff its restriction to X is a section of I_Y(H); all H^0(O_X(H)) are ambient linear forms by Segre embedding. Thus actual pure vectors of Y **span precisely ker F_*** in V, not merely some smaller span. This removes the affine factor-zero boundary obstruction from the prior proof. No use of factoriality or Grothendieck–Lefschetz needed.

## 3. Replace previous small-k section gate
In accepted small-k actual theorem keep all rank/occupancy hypotheses:
A=kd+H,0<H<d,Llast=d−H,q=N−p=kS+σ,2≤σ<S,κ=S−σ,
1≤k<κ≤σk,e=κ−k>0,Llast≥H(e+1),
base k+1 affine tangents independent,(k+1)S≤N−T,T=2k+1,
p>B=a_min+N/a_min−2 (or independently accepted low-form partition irreducibility sufficient).
Replace a_min≥σ+2 and product(a_i−σ−1)>N−D by the above projective base bound F(σ+1)>N−D or simpler N/2^(σ+1)>N−D.

All section-based pair selection now follows verbatim from true integral projective Y and exact affine pure span, which are the only properties needed. Add p−κ−T genuine Y pure vectors preserving high direct and low by proper linear avoidances, W_pen=(k+1)S high direct. Actual Ψ on ker F_* onto Mat_{σ×k} by component restrictions. Choose κ final true Y pure marks with independent Ψ images (possible sequentially since κ≤σk and Y spans), avoid low C0+previous span, common opens on irreducible Y. Final K disjoint each A_i because single-component vector in ker F_* has Ψ0, injective Ψ|K. Low injective, actual block common output kernel zero, nonempty actual unrestricted pair rank open. Intersect with generic uniform f-defect incidence opens (using p>B or partition, not assuming same special Y tuple full spark). Accepted unavoidable defect e estimate dim bad output rankρ≤e+ρ, actual primal kernel bundle gives u+Llast R≤H(e+R), R≥1 from this witness, contradiction under Llast≥H(e+1). Thus same expected mixed full rank. No min-dimension width or section affine regularity gate.

## 4. One genuine exactly all-rank nonperfect format from every sufficiently large core, explicit
Take ANY actual positive-dimensional core factor dimensions a_i≥2 with m≥3, S≥24, N≥2S^3 (no fixed factor count, ratio, or lower min dim growth assumed). Define
```
k=floor(5S/6), q0=kS+5/2,
d = an integer nearest to d* = N S/q0 − S.
```
Then the genuine format (a_1,…,a_m,d) has expected dimensions at EVERY integer secant rank. Exact all gate checks:
* q0≤S² for S≥24, d*≥N/S−S≥2S²−S, so d>S, integer rounding ≤1/2.
* q_real=NS/(S+d), |q_real−q0|=q0 |d−d*|/(S+d)≤S²/[2(2S²−1/2)]<1/2. Hence kS+2<q_real<kS+3 strict, nonperfect continuous critical x=N−q_real. Actual r_floor=N−kS−3,r_ceil=N−kS−2. Set p=A=r either. r/d=q_real/S+error, |error|<1/d<1/S, gives k+1/S<r/d<k+4/S<k+1. Thus true floor quotient k, H>0 and H/d<4/S, actual σ3 lower and σ2 upper.
* κ=S−σ, e=κ−k≥S/6−3≥1, e+1≤S/6 using k≥5S/6−1 and σ≥2. κ≤σk because k≥S/2. Llast/H>S/4−1≥S/6≥e+1. All exact arithmetic.
* p≥N−S²−3, B≤N/2+S−1 (a_min≤S+1 and≥2), so p>B by N≥2S³. Also N>(k+1)S+2k+1 (≤S²+3S+1), exact penult. Actual base k+1 independence from primary BC Cor3.5 N/(S+1)−(k+1)≥2S³/(S+1)−S−1>S+1 for S≥24.
* N−D=T+kS=k(S+2)+1≤(S+1)². Worst σ3, N/2^(σ+1)≥N/16≥S³/8≥3S²>(S+1)², projective section gate true. This is the important new feature even if some/all a_i=2.
Hence both true critical ranks exactly expected by §3, and all ranks by actual subset and extension monotonicity. This gives explicit genuine **nonperfect** formats with d≈N/S, q≈5S²/6, k≈5S/6<κ, outside prior X≥2S grouped theorem and single occupancy q≈S layers. In particular any sequence of actual cores with S→∞ and N/S³→∞ (e.g. arbitrarily many fixed small dimensions including all binary, or ≥4 scaled base axes with arbitrary fixed factors) yields such a true very-wide-last shape at every sufficiently large member, without min-size conditions. Scope is explicit chosen d family and stated mixed small-k sufficient gate, not arbitrary d around N/S nor general AOP.

Primary BC actual base far-rank and accepted generic incidence/primal kernel-motion geometry only. New projective Koszul span theorem elementary genuine multilinear geometry, formalization pending.
