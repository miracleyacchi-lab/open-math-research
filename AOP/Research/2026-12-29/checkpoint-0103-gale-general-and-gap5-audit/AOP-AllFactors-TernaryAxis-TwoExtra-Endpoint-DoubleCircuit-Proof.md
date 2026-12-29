# Ternary lower two-extra endpoint q=L−1 via two circuit perturbations and polynomial rank-two obstruction

Status: new mathematical proof, independent audit requested. It proves the formerly omitted endpoint using a different actual deformation (not marginal cubic jets). Together with the reflexive interior theorem and grouped q=L endpoint, it gives a clean sufficient all-remainder theorem for ternary axes in many bounded-factor formats. No claim about all chosen axis sizes or unrestricted factors.

## 1. Setting

Chosen vector dimension3, other Segre Y with projective sum L, affine ambient W dimension M, maximum projective factor h. Common pure-direction budget γ along chosen axis only, t≥e2, M≥(L+2)^4, h≤L/32, L≥300. Suppose
M=γ+t(L+3)+L+1
(effective r=L+1, q=L−1). Desired lower rank s=3t+2 has room 3q−2L=L−3>0, and s+1 grouped fills. No pure arithmetic assumptions are imposed; γ may be positive.

Write A,B,C for generic actual tuples of Y marks of sizes t+1,t+1,t respectively, P common marks size γ. Place A,B,C in independent singleton axis vectors e_A,e_B,e_C. In the A slice and B slice respectively, each tangent plus simple contribution count is M+1 and rank M, giving exactly one relation in each; in the C slice the nominal count/rank M−(L−1) is independent, by t or t+1 independent Y tangents from the original BC bound plus genuinely generic simple lines. These are simultaneous nonempty opens on same actual Y mark parameters. At this grouped specialization the parent has lower deficit exactly two. Its two relation vectors come only from the corresponding overfilled singleton slices, not from arbitrary blockwise relation spaces.

We prove there are two actual infinitesimal moves of marks from A and B toward e_C whose detected relation vectors in the C-slice quotient are independent. Then keeping all independent old columns and replacing the two dependent columns by the true normalized relations divided by the move parameter gives a nonzero full expected lower minor.

## 2. One group's actual relation vectors span at least two dimensions in the deficient quotient

Fix all marks except one p∈B, with the remaining B tuple denoted B⁻ (size t). Their generic choices make
W = (⊕_{a∈A} T_a) ⊕ span(B⁻∪C∪P)
a direct-sum vector-space basis (the latter span is of independent simple lines). Indeed the count is (t+1)(L+1)+2t+γ=M; t+1 generic tangents are independent and the simple lines are general. Define
Z⁻ = W/[Σ_{c∈C}T_c + span(A∪B⁻∪P)], dim Z⁻=L.
This follows from t generic tangents plus the listed generic simple lines, count M−L. Each T_a/Ca maps isomorphically onto Z⁻: adding T_a gives t+1 tangents and the remaining generic simple lines, count M, and they are actually independent. Let D_a:W→Z⁻ be the linear map taking the T_a summand in the first direct decomposition, then projecting to Z⁻. Write π:W→Z⁻ for the natural projection. Since all remaining simple lines of the first decomposition lie in the second denominator, Σ_{a∈A} D_a=π. At each mark a, D_a's first jet on the chart tangent coordinates is a vector-space isomorphism W_chart=C^L→Z⁻, while all D_b (b≠a) kill T_a, and every D_b(a)=0.

The A-slice unique relation obtained by adding p is precisely its expression in the first basis. Its nonradial tangent contribution from each a has projected value D_a(p) in Z⁻; adding the missing p to the C-slice denominator gives Z=Z⁻/Cπ(p), so these relation contributions project to D_a(p) mod Cπ(p). We will prove that for general pure p the vectors D_a(p) span dimension≥3 in Z⁻. Since their sum equals π(p) (nonzero at generic p), the A contributions in Z span dimension at least two. This uses actual relation coefficients, not assumed independent projections.

## 3. At one A mark, many other row quadratic jets jointly have independent coefficients

Suppose contrary that the row matrix with vectors D_a(p) has rank≤2 at all pure p (generic rank≤2 also gives this identically by polynomial minors). Fix a distinguished a∈A and m=floor(H2dim/L), where H2dim=Σ n_i n_j is the mixed quadratic coefficient dimension on the actual product chart. We have m≥2 and m≤t, since t≥e2. Select any m other A indices b.

Their quadratic jets Q_b(v) in Z⁻ at a have altogether mL independent scalar component forms in the mixed quadratic space. Here is the exact reason: let A_tan be the direct sum of all T_a; E2(a) meets A_tan exactly in T_a by the fixed-subspace stationary lemma (with t+1 tangents; M≥(L+2)^4 and t≤M/(L+3) give the required gap g−(t+1)≫e2). Remove the nonradial L tangent dimensions of the m selected b marks from A_tan, retaining each radial Cb. The remaining tangent-plus-line subspace has dimension (t+1)(L+1)−mL and contains T_a. Adding E2(a) increases its dimension by exactly H2dim≥mL, since E2(a)∩A_tan=T_a. Then adding the genuinely generic B⁻, C, P simple lines fills W (the count is at least M); these are independent choices and pure points span every quotient, so generic simple-line additions realize the maximal dimension. This condition is simultaneous with the basis conditions of §2. Thus E2(a)/T_a maps onto the quotient by the original basis except those m removed nonradial tangent groups. That quotient is identified by their D_b row maps with (Z⁻)^m, since each T_b/Cb maps isomorphically to Z⁻. This proves independent mL mixed quadratic component forms. No separate genericity or independence of quadratic tuples was presumed.

Identify Z⁻ with the chart tangent-coordinate space V=C^L by the invertible first jet of D_a. Along p(ε,v) in the genuine product chart at a, row a is ε v+O(ε²) and each selected other row b is ε² Q_b(v)+O(ε³). The rank≤2 assumption, rescaling row a by ε⁻¹ and all selected others by ε⁻², forces
rank(v, Q_1(v),...,Q_m(v))≤2
for every v by taking limits. Each Q_b is a homogeneous quadratic vector of mixed monomials, hence vanishes on any single-block coordinate subspace V_i. We next prove this is impossible with their independent mL scalar components.

## 4. Algebraic rank-two obstruction for many independent mixed quadratic rows

Let S=C[v_1,...,v_L], V=⊕V_i, max dim V_i=h. The cokernel of the column map S(-1)→S^L given by v is reflexive, by the free-resolution/depth proof in Reflexive-Module-RoomOne §4 (rank-drop only at origin, codim L≥3). A nonzero Q_b cannot be rationally proportional to v: if it were, the coprime coordinate entries of v imply a polynomial quotient of degree one, and vanishing on each block forces that linear quotient to vanish on all V. Thus at least one class σ_1 of Q_1 in Coker(v) is nonzero.

Divide σ_1 by all its irreducible homogeneous divisorial factors until reaching a primitive class τ having no height-one divisorial zero. This is legitimate by reflexive height-one intersection, exactly as in the room-one proof: dividing by such a factor gives a global homogeneous cokernel element, lowers its degree by at least one, and negative graded pieces vanish. Since original degree two, write σ_1=fτ with deg f=d∈{0,1,2}, τ degree2−d. The rank≤2 condition implies every other σ_b is proportional over the fraction field to τ. At every height-one prime, Coker(v) is free and τ primitive (at least one coordinate unit); since σ_b is integral, its scalar ratio is integral there. By UFD the ratio is a polynomial g_b, homogeneous degree d. Choose a homogeneous vector-polynomial lift R(v) of τ of degree2−d. Exactness gives
Q_b(v)=g_b(v) R(v)+ell_b(v) v,
ell_b homogeneous linear, for every selected other row b.

If d=0, all g_b are constants. Since any difference with a constant multiple of Q_1 is proportional to v and mixed, its linear scalar coefficient must vanish blockwise, giving proportional quadratic vectors and contradicting component independence (m≥2).

If d=2, R is a nonzero constant vector. Mixed vanishing on each V_i forces ell_b to vanish on every block except perhaps a unique one-dimensional block spanned by R: for generic v in any other block, R and v are independent, so both coefficients vanish there. Therefore all ell_b are multiples of one fixed covector (or all zero). Modulo CR, all Q_b components are multiples of ell_0(v)(v mod CR). The component span across all m rows has dimension at most (L−1)+m, counting each remaining R-coordinate separately. This is <mL, contradiction.

If d=1, write R(v)=Fv for a linear endomorphism F of V, and g_b linear covectors. Call an original block active if some g_b is nonzero on it. On each active block, the equation g_b(v)Fv+ell_b(v)v=0 for v in that block forces F to restrict to a scalar λ_i times the identity inclusion (for generic v, Fv is proportional to v; linearity implies the scalar property). Then ell_b|V_i=−λ_i g_b|V_i for all b. On inactive blocks all g_b and ell_b vanish. Let V_active,V_inactive have dimensions A_dim,B_dim. Put Λ=the block scalar map on V_active. Thus for any b,
Q_b(v)=g_b(v)Fv−g_b(Λv_active)v,
with g_b annihilating V_inactive.

The g_b are independent: a nonzero linear dependence of them would give same dependence of ell_b and Q_b, contrary to mL component independence. In particular m≤A_dim. Let G=span(g_b), dimension m. If a nonzero g=Σ c_b g_b annihilates F(V_inactive), the corresponding Q_g=Σ c_b Q_b has
g(Q_g(v)) = g(v)[g(Fv)−g(Λv_active)] = g(v)g(Fv_inactive)=0.
This is a nontrivial constant linear dependence of the scalar components of all Q_b (some c_b≠0 and g nonzero), impossible. Thus restriction G→F(V_inactive)^* is injective and m≤B_dim.

Every Q_b vanishes identically on V_inactive, not just each inactive block. Among mixed quadratics, the subspace vanishing there has codimension
H2_inactive=Σ_{inactive i<j} n_i n_j≥(B_dim²−h B_dim)/2.
But m=floor(H2dim/L) gives H2dim−mL<L. Under h≤L/32,L≥300, H2dim≥(L²−hL)/2≥31L²/64, hence m≥31L/64−1≥15L/32. Since B_dim≥m and h≤L/32, the above codimension is at least (15L/32)(14L/32)/2=105L²/1024>L. This contradicts mL independent components all vanishing on V_inactive. This exhausts d=0,1,2.

Accordingly the assumed rank≤2 row matrix D_a(p) is impossible. For generic pure p its rank≥3, proving §2's actual relation-contribution span≥2.

## 5. The other group's relation has a nonzero contribution, by a genuine binary joint map

For any fixed b∈B, the B-slice unique relation has a nonzero nonradial contribution at b: otherwise the relation would involve only the t remaining full tangents and all actual generic simple lines, which are independent by the same grouped dimension argument. In W modulo the common span S=span(A∪B∪C∪P), this contribution is a nonzero projective tangent direction at b whose image is in the span of tangents at B\{b}. If it also vanished in the deficient C-slice quotient Z, it would belong to the kernel of the two simultaneous projective tangent maps relative to the B\{b} and C tangent spans with common S.

These two maps are precisely the actual joint first jets at genuine shared point b of the audited binary mixed theorem: group t points at B\{b}, t points at C, common γ'=γ+(t+1) pure points from A,P, and add b as the single shared mark. The grouped remainder is
M−γ'−t(L+2)=L,
so its effective q_bin=L−1, and the exact lower derivative demand is L. The binary mixed theorem therefore gives joint first-jet injectivity at generic b with all these genuine shared marks, no abstract independence assumption. Its size/h/t gates are satisfied here. The nonradial relation contribution thus cannot vanish in Z. This property is a simultaneous nonempty generic open, compatible with §2–4's generic data and p choices.

## 6. Two actual axis moves complete the lower rank

Choose a b contribution nonzero in Z. Since A contribution span in Z has dimension at least two, choose a∈A whose relation contribution is not collinear with that of b. Move just their chosen-axis vectors from e_A,e_B to e_A+ε e_C, e_B+ε e_C, leaving every pure Y mark unchanged. In the genuine tangent-column description, the three independent chosen-axis variation columns at any mark are constant pure columns y⊗e_i; only the nonradial Y-tangent columns scale with the mark's actual chosen-axis vector. Hence the derivative of the old A relation under this move, modulo the old grouped span, is exactly the selected A contribution in the C quotient Z. The old B relation gives exactly the selected B contribution, without cross terms: a mark from the other group occurs in that relation only through its constant simple pure line column. For each ε≠0 these relation combinations are legitimate true tangent columns, and division by ε yields the independent two leading quotient directions.

Keeping a basis of the old grouped tangent span and the two normalized relation columns gives a nonzero expected-rank minor at the ε→0 limit, hence at an actual nonzero ε. This repairs exactly the original two deficits and proves the lower mixed rank. Upper rank s+1=3(t+1) fills by grouping all three t+1 tuples, since (t+1)(L+3)+γ−M=2>0. As usual all lesser and greater ranks follow. This proof uses a real simultaneous two-site deformation, an actual basis decomposition of generic tangents and simple lines, and a polynomial obstruction with independently justified joint quadratic components. It does not assume separate local certificates can be added without common-mark checks.

The arguments extend to h and L satisfying the exact numerical condition m=floor(H2dim/L)≥2, m>h/2, (m²−hm)/2>L, along with the binary/BC size gates and m≤t; h≤L/32,L≥300 is a convenient sufficient package. No claim is made for all c,j endpoints, but the rank-two obstruction is a potentially reusable model for several simultaneously overfilled groups.
