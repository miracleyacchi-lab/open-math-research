# Generic pure quotient triple-intersection lemma by Segre rank-one factorization

Characteristic-zero actual geometry for one high-to-low last-axis rounding transfer, beyond near-boundary h≤S−2. Exact conditional theorem: initial (2k+1) base tangent spaces independent (can use smaller-factor AOP or established base rank), r≥ceil(N/2). Proves SINGLE edge maximal rank, not whole simultaneous rounding transfer or all interior AOP.

## 1. Rank-one preservation obstruction in two linear maps

Let V=⊗_{j=1}^m V_j (each dim≥2), N=dim V. Suppose two linear maps f_1,f_2:V→E jointly span E, dim E=c≥2, not globally proportional. Assume their values at every decomposable pure point x form a dependent pair in E. Writing coordinate values on variable factor vectors gives a 2×c polynomial matrix of rank≤1, all entries multihomogeneous degree (1,...,1). All 2×2 minors vanish identically (pure vectors parameterized by all factor coords).

By polynomial UFD, choose a nonzero column (a,b), divide common gcd to primitive pair (a',b') coprime. If either primitive component zero, rank-one minors force other entire row zero; excluded nonproportional. For every other column (u,v), a'v=b'u implies u=a'g_j,v=b'g_j by coprimality. All factors may be taken multihomogeneous: factor of a group-homogeneous polynomial is homogeneous in that degree (highest/lowest nonzero terms in integral domain), apply each group separately. Thus a',b' have same multidegree epsilon∈{0,1}^m, and every nonzero g_j complementary multidegree 1−epsilon. Let I axes epsilon=1, J complementary. If I empty primitive pair constants gives proportional f maps; if J empty g_j constants gives joint image dimension≤1; both impossible. The primitive pair defines two independent linear forms on V_I=⊗_{I} V_j (independent because otherwise f maps proportional); vector G=(g_j) defines linear map V_J→E of rank c (joint image spans E). Exact factorization on pure points:
 (f_1(x),f_2(x))=(a'(x_I)G(x_J), b'(x_I)G(x_J)).
No general rank-one preserver theorem needed.

If both f_1,f_2 kill t previously fixed generic pure marks, then at each mark either a',b' both zero or G zero (or both). Projections of these generic actual marks to every factor-subset tensor space are full-spark up to that space's dimension: pure products span it, hence any prescribed at-most-dimension subset independent on nonempty open, finite intersection for all subsets and partitions. This holds even when a',b',G determined by the marks. Assign each mark to one vanishing factor; I count≤N_I−2, J count≤N_J−c by independent projections in those kernel subspaces. Therefore
 t+c ≤ N_I+N_J−2 ≤ N/2,
 last because N_I,N_J≥2 and (N_I−2)(N_J−2)≥0. This counting inequality is an exact obstruction to universal pointwise rank≤1 under conditions.

## 2. Pure-quotient triple arrangement and two-map coker

Fix three subspaces A,B,C of V (or starting quotient W), initially pairwise AND jointly independent (direct total sum). Successively quotient by generic pure mark lines from original Segre, after some previously fixed marks already quotiented; generic pure images span each quotient, so for each sum of any subset of A,B,C, its dimension after next quotient is unchanged if proper (new generic pure line outside), or drops by1 if equal whole W. Thus at every stage each pair either direct (if sum proper) or spans W, and every subset dimension expected up to ambient. Assume A,B,C individually remain proper at final stage, hence all intermediate. Let map
 T:A⊕B⊕C→W⊕W, T(a,b,c)=(a−b,a−c),
 E=coker T, f_1(p)=[(p,0)], f_2(p)=[(0,p)].
They jointly span E; E dimension =2dim W−dim A−dim B−dim C+dim(A∩B∩C).
Upon quotient by a pure line span p, the new T image is exactly projection of old imT, and new E is exactly E/span(f_1(p),f_2(p)). This identity remains valid even when individual subspaces lose dimensions; no hidden generic-projection intersection assumptions.

When E nonzero, f_1,f_2 are NOT globally proportional under these pair conditions. Indeed kernels:
 ker f_1=B+(A∩C), ker f_2=C+(A∩B), ker(f_1+f_2)=A+(B∩C).
If f_1=0, then either A+C proper hence direct so B=W contradiction, or A+C=W and f_2 kills A,C (as f_1+f_2 kills A), contradiction joint E nonzero. Analogous f_2=0. If f_1+f_2=0, use B+C proper/direct giving A=W contradiction, or B+C=W then both maps zero. If both maps and sum nonzero but proportional, they both kill A,B,C. If their total sum spans W, contradiction; if proper, quotient E maps onto (W/(A+B+C))² and projected f_1,f_2 have independent coordinate images, also contradiction. All cases exhausted.

Thus for dim E≥2 either some pure p gives independent f_1(p),f_2(p) and generic next pure quotient removes exactly2 dimensions, or every pure point dependent and §1 applies to lifted maps on full original V because all already-quotiented pure marks killed both. In latter case at stage t pure marks total, c=dim E obeys c+t≤N/2. Regardless, whenever E nonzero the next generic pure quotient removes AT LEAST 1 dimension, since pure points span and f maps jointly span E.

Suppose final total number of quotiented generic pure marks r≥ceil(N/2). Start at stage t0, total initial dimensions direct, c0=2(N−t0)−dimA−dimB−dimC. If always rank2 until E dimension≤1, final E has dimension max(0,c0−2(r−t0)). If a first dependent-only stage occurs with c≥2, inequality c+t≤N/2 and subsequent r−t≥c generic pure quotient steps (at least1 each) kill E entirely. This is possible only if expected lower bound 2(N−r)−dimA_final−dimB_final−dimC_final≤0. If individual A,B,C dimensions unchanged (as here final individually proper and expected dims), conclude in every case
 dim E_final=max(0,2(N−r)−dimA−dimB−dimC),
 i.e. triple intersection has minimal dimension max(0,dimA+dimB+dimC−2(N−r)). This is a genuine statement about successive generic pure projections, not generic arbitrary linear projection asserted equal without proof. All generic choices can be imposed simultaneously with existing pure full-spark conditions for every partition; finite open intersection at each stage, or parameter argument on irreducible space of remaining marks.

## 3. Actual high-to-low repair map for one edge

Base Segre dimension S, product ambient N. Fix 2k+1 actual generic base pure marks, k≥1, such that their AFFINE tangent sum is direct, dim (2k+1)(S+1) (proved base secant independence at that rank; conditional). Partition into A one mark tangent, B k other high-group tangents, C k low-group tangents. Quotient first by pure span of these 2k+1 own marks. Since affine tangent groups mutually independent, this leaves direct A dim S, B,C dim k S in W0=N−(2k+1). Then add r−(2k+1) other generic actual pure marks to pure quotient, where r≥max(2k+1,ceil(N/2)) and q=N−r=k S+σ with 0<σ<S. All group subspaces remain proper; A,B,C dimensions preserved (q>kS). Pair sums expected by pure spanning. Lemma §2 gives
 dim(A∩B∩C)=max(0,S−2σ).
High basis group k+1 reduced tangent spaces map direct domain into Q with image full; kernel K dimension S−σ. Projection of a relation in K to its chosen A mark is injective (other k B tangent spaces independent after quotient since kS<q) and image exactly A∩B. Low group cokernel Q/C dimension σ. Actual first order variation of only chosen high mark's last coordinate into this low target sends relation to projection A∩B→Q/C (other high base components unchanged). Kernel of that transfer exactly A∩B∩C, so full possible rank
 (S−σ)−max(0,S−2σ)=min(S−σ,σ).
Thus a single high-to-low basis-group rounding edge admits maximal actual transfer on generic marks under displayed assumptions. Works for every chosen high mark or chosen groups simultaneously by finite generic opens. No assumption every such edge's images/kernels independently positioned, and this alone does not imply arbitrary multiple high/low group repairs (need simultaneous weighted matrix rank). It is a tool toward balanced/interior AOP, with r≥N/2 and initial base tangent independence as explicit restrictions.
