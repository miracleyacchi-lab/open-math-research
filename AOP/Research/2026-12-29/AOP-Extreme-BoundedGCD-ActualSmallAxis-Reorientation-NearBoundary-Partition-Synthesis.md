# Bounded-gcd extreme critical ranks by reorienting one genuine fixed small axis

30 December 2026 JST. New exact mathematical candidate (independent audit requested). Different route from graph-bank full-jet, valid even when gcd(q,S)=1. No H3 Leanization, no arbitrary fused tensor axis.

Dependencies (already independently accepted):
- AOP-NearBoundary-Arbitrary-Active-Subset-OneAxis-Mixed-Rank.md, exact q in [S+1,2S−2] ordinary/all-active last-width theorem for base of at least three actual factors.
- AOP-Unequal-NoWidth-UniversalHyperplane-CokerMotion.md, genuine one-occupancy physical last-axis motion.
- AOP-Unequal-NoWidth-DoubleOccupancy-AllRemainders-AllFixedAspectRays.md and AOP-Unequal-DoubleOccupancy-PartitionIrreducibility-MixedScale-AllRanks.md, exact double-occupancy repair and partition irreducibility premise (P).
- AOP-Grouped-HighK-Automatic-Partition-ThreeHalvesSharperGate.md, its §1 single-high extension and exact double occupancy choice. Only actual local gates are used, NOT the strong sufficient numerical (A′) gate.

## 1. Statement
Let physical Y be a product of actual nontrivial factors, with vector product W→∞ and projective dimension D=o(b) for actual axis B of vector dimension b→∞. Assume Y contains an actual fixed vector dimension a≥3; deleting THAT factor leaves Y0 with at least two actual nontrivial factors (vector W0=W/a→∞, projective D0=D−a+1). Define S=D+b−1,N=W b. For any integer p=N−q with x=q/S bounded in a fixed compact interval satisfying
   a < x < 2a.
Take c=floor or ceil(p S/q). Let H=p mod a, L=a−H. When H>L, also require a uniform positive margin x>2a−H; no extra condition when H≤L. Then for all sufficiently large parameters, actual format Y×B×C_c at rank p attains expected affine tangent rank min(N c,p(S+c)).
Consequently a simple whole-residue sufficient gate is x/a in a compact subset of (2−(floor(a/2)+1)/a, 2); this lower endpoint has a≥3, strictly greater than1 and strictly less than1.5. Under that gate both adjacent c and every actual appended width at this fixed p follow by projection/embedding, regardless gcd(q,S). More generally the stated per-phase H gate applies simultaneously to both adjacent c and hence all widths at that p.
There is NO requirement that D large enough for a fixed projected M, no reduced-width condition, no W/t relation. W→∞ is essential to the inequalities supplied here. No conclusion for binary-only Y, bounded W, or fixed x outside the axis/phase gate.

## 2. Reorient the actual factor a as last; genuine base k+2 independence

Write p=a k+H. Original actual c satisfies
 c=p/x+O(1),   δ=p(S+c)−N c=pS−q c,   |δ|≤q=O(b).
Since W→∞, c/b=W/x−1+o(1)→∞, S/c→0, p/c−x→0. Reoriented base actual Y0×B×C has
 N'=W0 b c=N c/a,  S'=D0+b+c−2=S+c−a,
 and chosen actual last width a. Its ordinary rank remains p.

To supply true base tangent independence at k+2, consider actual Y0×B as base for appended C:
 N0=W0 b, S0=D0+b−1=S−a+1,
 r_b=k+2, q_b=N0−r_b=q/a+H/a−2.
Thus q_b/S0−x/a→0 uniformly; in particular S0+1≤q_b≤2S0−2 eventually, with at least three actual factors in Y0×B, so the exact accepted near-boundary all-width theorem applies to actual rank r_b in Y0×B×C.
Check subabundance, rather than presuming it at this base rank:
 a r_b(S0+c)−N c
 =δ−p(a−1)+(2a−H)(S0+c).
After dividing by c this is at most −x(a−1)+2a+o(1)<0, since x>a and a≥3 with compact margin. (The original δ/c=o(1) since q=O(b) and c/b→∞.) Hence the supplied actual near-boundary tangent-span theorem does yield INDEPENDENCE of k+2 genuine affine tangent spaces in the reoriented base. All k,k+1 subsets inherit it. This uses the actual prior theorem and true exact lower sign; no projected unrelated critical assumption.

## 3. Actual partition condition uniformly over ALL partitions

Recall exact needed (P) on reoriented base: for every nontrivial partition I|J of its actual factors ordered by α=N_I≤β=N_J, put t=max(0,k−α+1), z=max(0,p−α+1). We require τ_J(t)+z−t≥β, with actual generic tangent rank τ on the J-subproduct. The coordinate ruling inequality τ_J(t)≥min(β,t A_J), where A_J is any genuine one-axis vector dimension there, was proved in the cited partition source. If t≥β/A_J, this gives full span; alternatively z≥β suffices by pure span extension since z≥t.

The following estimates hold uniformly even if the number of retained factors varies. We use k/W0 b→1 and p/W0 b→a, because q=O(b), W0→∞. Also c/k−a/x→0 with uniform gap c/k<1.
* If both large dimensions b,c lie in the same partition side, it must be J: the other side product α≤W0, whereas b c/W0→∞. Nontrivial I has α≥2. Then t≥k−W0+1≥W0 b/2 eventually, and β/c=(W0/α)b≤W0 b/2. The true C-axis ruling fills J.
* If b,c on opposite sides and α=A b≤β=B c with positive integral actual small-factor products AB=W0, then B≥2 eventually. For B=1 one would have α=W0 b and β=c, contradicting c/(W0 b)→a/x<1. Thus α≤W0 b/2, and t≥k−W0 b/2+1≥W0 b/3 eventually, greater than B (since B≤W0 and b→∞). The true C-axis ruling fills J, where β/c=B.
* Otherwise α=A c≤β=B b and AB=W0. If A=1, then t=k−c+1≥ε W0 b for some fixed ε>0, so t≥B=W0 eventually and the true B-axis ruling fills J. If A≥2, α+β≤2β=2B b≤W0 b, whereas p>W0 b eventually. Thus z≥β by pure coverage.
Exhaustive, exact physical subproduct partitions, and each estimate uniform via the compact x/a gap and W0,b growth. Hence (P) is satisfied. Every actual nonzero low-cokernel form is irreducible by the accepted partition lemma. No p>B estimate assumed, no BC far-subgeneric approximation used.

## 4. Actual penultimate and component gates

In reoriented actual quotient q'=N'−p. If q'≤k S' or q'≥(k+1)S', direct sign-compatible k/k+1 ordinary grouping works by genuine base k+1 independence then adding generic actual p radial marks. Otherwise write 1≤σ=q'−k S'≤S'−1, κ=S'−σ. Here
   k/S'−x/a→0,
   a σ−H S'=a N'−p(a+S')=−δ, hence σ/S'−H/a→0.
Exact δ=O(b)=o(S') gives all strict eventual margins.
If H=0, use all-low direct grouping (k S'≤q'). If 1≤H≤L, apply single-high v=1:
 k≥κ eventually since k/S'→x/a>1. Penultimate room for each high/low pair is
 N'−(k+1)S'−(2k+1)=(a−2)k+H+σ−S'−1>0
since a≥3 and k>S' with strict growing margin. Actual k+1 base independence, (P), and H≤L give both signed rank outcomes from the accepted one-high proof; the replacement of p>B by (P) is legitimate because irreducibility of every low-cokernel form was its only use (§3).
If H>L, then H≥floor(a/2)+1, and the stated compact phase margin x>2a−H gives
 k+1>2S'−σ
eventually. All actual v=1/2 component evaluation widths are therefore valid. Maximal high/low penultimate room is now
 N'−(k+2)S'−(2k+2)=(a−2)k+H+σ−2S'−2.
For a≥4 this is positive eventually since (a−2)k>2S' with fixed growing margin. For a=3 the only high-majority H=2; then exact expression k+σ−2S' is positive by the stronger margin just checked. Thus actual k+2 independence and true room suffice for genuine double-occupancy grouping into pairs (and one singleton when required), H' =ceil(H/2)≤a−H', as in the independently verified theorem. Partition (P) supplies every needed common irreducibility. Its physical maximum-rank motion gives both signs. No doubled group is used where its room or component-width gate fails.

Consequently expected rank at fixed p in the original format (permuting the actual factors back) holds for both actual c adjacent to p S/q. Projection to smaller c preserves full span; embedding to larger c preserves independence by adding p independent pure radial slabs. The common boundary if c integer is perfect. Thus all actual c at this p are covered, as claimed. In a full ordinary format whose true critical p's have these same sufficient margins, both criticals follow separately; smaller/larger ranks by actual deletion/addition. No assumption consecutive p have same remainder: a whole-residue gate deliberately handles every H.

## 5. Recursive physical subproduct extension
The proof of §1 used only actual base k+2 independence, not the near-boundary theorem elsewhere. Thus if Y contains an actual finite list of fixed dimensions a1,...,aJ, all ≥3, such that deleting these leaves at least two actual factors, write P=prod a_i (fixed) and require x/P in a fixed compact subset of (2−(floor(aJ/2)+1)/aJ,2) or more safely (1.5,2). Then replace the §2 near-boundary consumption recursively as follows.

At first reorientation rank k+2 on Y0×B×C has new deficit ratio x1=q_b/S0→x/a1. For subsequent removal, its W0→∞, D0=o b remain. Its actual appended width C need not be the rank's own adjacent critical width; the sub-theorem guarantees all appended widths via its own adjacent-width proof. Its genuine lower sign is shown by the local arithmetic §2 at the PARENT adjacent width, so once the child supplies all-width expected rank we consume true independence. At each successive removal j<J, ratio x_j = x/(prod_{i≤j}a_i)+o(1)> 3 (indeed >1.5 a_{j+1} if next factor ≥3 except the final lower endpoint), so corresponding reorientation evaluation and room gates hold with strong margins, even if x_pre/a_j exceeds 2. Sections 3 and 4 use only lower bound ratio>1 with phase margin; no upper ratio2 is needed anywhere except the final invocation of the near-boundary all-width theorem. For the last removal j=J, new ratio x/P is in (1,2), and its whole-residue gate holds. The ultimate base Y_trim×B has ≥3 actual factors, so its child rank in q/S∈(1,2) is exactly supplied.

All finite recursive gates hold with uniform margins, genuine fixed actual factors only, no fusing their product into one vector space. For clarity standalone simple gate x/P∈(1.5,2) uniformly suffices for every step. This gives additional gcd-free exact bands for actual retained products with several fixed nonbinary axes; it does not imply arbitrary x or binary-only shapes.

## Status
Candidate new exact signed rank proof independent of marker full-jet. Requires W→∞ and at least one actual fixed a≥3 meeting a true ratio/phase, or physical recursive list as stated. Intended as a partial escape from remaining bounded-gcd extreme gaps. No all-AOP, all-small-axis, binary or finite-W conclusion. Independent audit requested.
