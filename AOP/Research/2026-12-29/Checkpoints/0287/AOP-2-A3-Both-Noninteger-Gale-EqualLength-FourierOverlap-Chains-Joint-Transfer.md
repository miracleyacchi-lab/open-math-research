# Three-factor a3 both Gale degrees nonintegral: equal-length Fourier overlap chains and exact joint transfer

30 December 2026 JST. New exact arbitrary-size mixed-ratio expected tangent rank theorem. Independent review pending. Extends the approved fixed-root integer-opposite-degree Fourier proof by true overlapping moment intervals, retains the pole cokernel, and uses a single common physical perturbation across all Fourier residues. No finite-dimensional numerical rank scan.

## 1. Statement and integer gates

Use exact conic Gale notation b,c,r,p,q,u,v as before: b,c≤r≤2b,2c, p=r-b, q=r-c, u=2b-r, v=2c-r. Assume
    p=k u+h, k≥1, 0<h<u, P=k+1,
    kq < v < Pq,  Δ=v-kq, q=NΔ for integer N≥2,
    Δ≥2k+3.
Thus BOTH degree ratios can be noninteger (v/q=k+1/N). Set L=P+2=k+3, D0=(L-1)N+1, z=u-h. Then r=v+2q=D0 Δ, and Pq-v=(N-1)Δ. The theorem is true expected tangent rank at this literal r on either side of the critical rank. It does not assume p/u rational with small denominator, and N,k arbitrary positive under the gates. Unequal chain lengths and Δ<2k+3 not claimed.

We use the prior exact two-pivot conic Gale criterion and mixed cross response. Partition r physical labels into z short X groups (size s0=2k+1, k pivot pairs+free) and h long (size s1=2k+3, P pivot pairs+free). Choose all t_i the r-th roots of unity, order along the circle and give each group one consecutive arc segment of physical positions, with its pivot pairs adjacent (take free label at an end). Since s0,s1≤Δ, each group's θ_i=t_i^{-D0} are distinct: θ_i cycles every Δ along this physical root order, with exactly D0 copies per residue overall. Distinct groups disjoint arcs. Use the true disjoint X baseline chart, so U_g supported exactly I_g, all entries nonzero, as before.

Pick P distinct poles ζ_j off all t_i. Set Z(t)=∏(t-ζ_j), D_j=diag(1/(t_i-ζ_j)), actual Q_i=Σ_j1/(t_i-ζ_j). L map is the literal -Σ A_j⊗B_j, same poles and physical t. F_g row/pole matrices and private-pole full row rank as in earlier source. For each short group choose nonzero ℓ_s∈ker F_s line, longs F_h invertible on the common pole open.

## 2. Actual Y powers produce equal chains of overlapping consecutive moments

Index the q columns of Y by chain ν=0,...,Δ-1 and position l=0,...,N-1. Set
    e_{ν,l}=D0 ν+(L-1)l, Y_{i,(ν,l)}=t_i^{e_{ν,l}}.
The full stack B_full=[Yᵀ;YᵀD;YᵀD_1;...;YᵀD_P] has moment numerators, after multiplying columns by Z(t_i) and local basis change, at degrees e_{ν,l}+d, 0≤d≤L-1. This is because Z,tZ,Z/(t-ζ_j) form a basis of all polys degree≤P+1=L-1. The intervals for fixed chain overlap exactly once between consecutive l (last of previous, first of next), have union [D0ν,D0ν+D0-1]. Distinct chains' intervals are disjoint and cover every degree 0,...,r-1. Therefore the physical B_full stack has rank r by the square Fourier evaluation, and its image consists of precisely the equality conditions on these duplicate moments, with no other equations: every consistent list corresponds to one list of r moments and Fourier inversion. The columns of [Y,DY] have distinct exponents e_{ν,l},e_{ν,l}+1 in 0..r-1, hence rank 2q. Y rank q, all actual primal B columns nonzero because no coordinate vector e_i is in span Y: its inverse Fourier transform has all r coefficients nonzero, whereas this span has support only the q selected exponents. Primal A nonzero by exact X chart. Consequently B_*:V=ker Yᵀ,YᵀD→C^P⊗C^q injective and Vimage characterized by the above overlaps with first two stack slots zero.

For β∈C^P define
    ω_β(d)=Σ_j β_j ζ_j^d/Z'(ζ_j).
As in the square stack proof, when the two base moments Yᵀv,YᵀDv vanish and pole-slot data at block (ν,l) have vector β a_{ν,l}, the transformed moments are ω_β(d) a_{ν,l}. This follows by the polynomial evaluation functional killing Z,tZ and evaluating the numerator quotients, identity basis proof from previous source.

Short s has L-kernel pole data ℓ_s⊗q_s. Write
    Λ_s=ω_{ℓ_s}(L-1)/ω_{ℓ_s}(0).
The denominators and Λ_s are nonzero generic in poles; proof below. Equality of consecutive duplicate moments is exactly
    ω_{ℓ_s}(L-1) q_{s,ν,l}=ω_{ℓ_s}(0) q_{s,ν,l+1}.
Thus the true short L-kernel is parametrized by independent a_{s,ν}=q_{s,ν,0}, with q_{s,ν,l}=Λ_s^l a_{s,ν}. Let Q_s(θ)=Σ_ν a_{s,ν} θ^ν. Fourier inversion on the unique r moments gives
    v_s(i)=α_s(t_i) Q_s(θ_i),
    α_s(t)=Z(t)/r · H_s(t^{-1}),
    H_s(x)= Σ_{l=0}^{N-1} Λ_s^l x^{(L-1)l} Σ_{d=0}^{L-1} ω_{ℓ_s}(d)x^d
             - Σ_{l=1}^{N-1} Λ_s^l ω_{ℓ_s}(0) x^{(L-1)l}.
The subtracted terms remove exactly the duplicate FIRST moment of each later block, retaining the previous last (equal here). Degree≤D0-1. The factor t^{-D0ν}=θ^ν comes from chain start. The Fourier inverse factor1/r is exact on all r roots. Define Q_s independently of Q_i conic values; their roles distinct.

For EACH fixed physical t_i, α_s(t_i) nonzero on a nonempty pole open, and ω_{ℓ_s}(0),ω_{ℓ_s}(L-1) nonzero. Bring the first P-1 poles to one distinct private pivot of each source pair, choosing the other pivot if the tested t_i lies in that pair; keep ζ_P generic away from physical nodes and zero. As before, row scaled F_s shows ℓ_s (normalized last coord1) tends e_P. Z(t_i), Z'(ζ_j) have nonzero finite limits at tested t_i by avoidance. Then ω(d)→ζ_P^d/Z_lim'(ζ_P), Λ_s→ζ_P^{L-1}. The retained chain moments form exactly a geometric sequence, H_s(x)→[Σ_{j=0}^{D0-1}(ζ_P x)^j]/Z_lim'(ζ_P), nonzero generic at tested t_i^{-1}. This also proves the two ω nonzero conditions. All are nonempty opens in the same pole space, including actual source pivot/free nodes.

Thus literal source diagonal vanishing is exactly Q_s(θ)=0 on the s0 distinct source residues. Since the Δ roots θ are distinct and Q_s degree<Δ, source combined kernel consists of one independent scalar Q_s(θ) for every residue NOT occupied by I_s. Its exact dimension Δ-s0, as Δ≥s1>s0.

Long h has L map injective: F_h invertible and B_* injective, so combined map injective with actual cokernel W⊕C^{I_h}, W the (N-1)Δ overlap residual coordinates defined below.

## 3. Distinct source propagation ratios Λ_s on the common fixed-root pole space

We need pairwise distinct Λ_s for the later actual W Vandermonde responses. Fix any two different short groups s,s'. We prove their ratio inequality is not identically false as a rational function of the common poles, at the FIXED t roots used above.

Bring ζ_1,...,ζ_{P-1} to one private pivot z_j in each pair of s, retaining a free last pole ζ=ζ_P away from nodes and the z_j. Then ℓ_s→e_P and Λ_s→ζ^{L-1}. Need first P-1 columns of F_{s'} at these z_j to be invertible. This is guaranteed by the consecutive-arc and adjacent-pair assignment of §1:
- The z_j all lie on the arc of group s, outside the disjoint arc of s'. Choose a point of the unit circle between physical roots cutting the ordering outside both interiors, and a Möbius map taking that cut to infinity and circle to real line. The t nodes become finite real values in two disjoint ordered intervals, z_j all on one side of s' pairs, and the adjacent pivot-pair intervals of s' are disjoint. Möbius difference formula gives row and column nonzero scalings, so the determinant of 1/[(x_a-z_j)(y_a-z_j)] is unchanged as regards nonvanishing when written in these real transformed values. The additional common free-node factor 1/(f_{s'}-z_j) is a nonzero column scale, and P_a(t_{f_{s'}}) a nonzero row scale.
- For all these real nodes, x_a<y_a in disjoint intervals, each entry 1/[(x_a-z_j)(y_a-z_j)] is the interval average of 1/(t-z_j)^2 on [x_a,y_a]. The distinct-node functions g_j(t)=1/(t-z_j)^2 on the single side interval containing all pairs form a complete Chebyshev family. Elementary proof: each leading Wronskian is a nonzero product of powers (t-z_j)^{-2}, nonzero row factorial/sign factors, and the Vandermonde in the distinct 1/(t-z_j), since g_j^{(a)}=(-1)^a(a+1)!/(t-z_j)^{a+2}. Nonzero leading Wronskians imply any nontrivial real linear combination of m functions has at most m-1 distinct zeros: induct on m, divide by the nonzero first function, differentiate, and apply Rolle; the new functions (g_{j+1}/g_1)' have leading Wronskians W(g_1,...,g_{k+1})/g_1^{k+1} by ordinary row operations, still nonzero. If all m disjoint interval averages of a nontrivial combination vanished, continuity and no identically zero interval give a zero interior to each of m intervals, contradiction. A singular real square evaluation-average matrix would give such a nontrivial real combination. Hence this determinant nonzero. This proves the desired first P-1 columns invertible for s'.

Now fix these z_j, consider ζ variable. Normalize ℓ_{s'},P=1 by the invertible first submatrix. As ζ tends one z_j, the last column tends its j-th column, so ℓ_{s',j}→-1, other first coordinates→0. Put Z0(t)=∏_{j<P}(t-z_j). The difference testing Λ_{s'} against ζ^{L-1} is exactly
    ω_{ℓ_{s'}}(L-1) - ζ^{L-1} ω_{ℓ_{s'}}(0)
      = Σ_{j<P} ℓ_{s',j} (z_j^{L-1}-ζ^{L-1})/[(z_j-ζ) Z0'(z_j)].
The ζ_P contribution cancels. As ζ→z_j the expression tends -(L-1)z_j^{L-2}/Z0'(z_j), nonzero because z_j is a physical unit root. Meanwhile ω_{ℓ_{s'}}(0) has nonzero leading simple pole 2/[(ζ-z_j) Z0'(z_j)] (the two terms of normalized ℓ near -1,+1), so this ratio defined. Choose actual ζ sufficiently close but distinct and avoiding all nodes, giving Λ_{s'}≠ζ^{L-1}. For that fixed ζ, perturb first poles slightly away from the s pivots: the two source ratios remain unequal by the nonzero limit, using ℓ_s→e_P. This proves Λ_s≠Λ_{s'} on a nonempty open. All pairs of groups and all earlier nonzero conditions meet on the one common irreducible pole parameter space. No need to change the t roots to achieve these pairwise opens.

## 4. Exact long cokernel projection and residuewise response for arbitrary pole vector

Use the actual mixed short→long transfer formula of the preceding source. At every pair (h,s) its normalized pole-space cross vector β_{hs} can be arbitrary by the free X coefficient perturbation (same actual formula with all P poles). The component nonzeros at fixed t hold by the private source-pivot limit ℓ_s→e_P used in the integer-opposite theorem: all source free/target nodes avoid those pivots, so each relevant R(z) tends nonzero single-pole value. Thus the desired β choices below are achieved by actual independent parameters per pair.

Identify T:C^P⊗C^q→W with the exact duplicate-moment difference map in §2: for each chain ν and l=0,...,N-2, retain difference previous last minus next first after the local numerator basis change with base slots zero. Its kernel exactly Vimage. This map is onto by dimensions dim Vimage=v and Pq-v=(N-1)Δ. A linear extension J:C^P⊗C^q→C^r of B_*^{-1} on Vimage is obtained by (i) form the moments with base slots zero, (ii) for each duplicate retain the first occurrence (discard later first moment), (iii) invert the resulting r Fourier moments with column Z factors. On Vimage all duplicates agree so J is actual B_*^{-1}. Let the extension E_h of baseline diagonal map be diag(U_h)|I_h times J restricted to I_h. This is a legal exact target-cokernel extension.

For input β⊗q_s with q_{s,ν,l}=Λ_s^l a_{s,ν}, the W response at (ν,l) equals
    η_s(β) Λ_s^l a_{s,ν},
    η_s(β)=ω_β(L-1)-Λ_s ω_β(0).
Fourier transform the Δ chain coordinates ν to the Δ evaluations θ (invertible Vandermonde). Thus W response at residue θ in its N-1 rows is
    η_s(β) (1,Λ_s,...,Λ_s^{N-2}) Q_s(θ).
The functional η_s is not identically zero because the pole values ζ_j^{L-1} are not all equal on the generic pole open (P≥2) and the functional coefficients are divided by nonzero Z'(ζ_j). Its kernel contains ℓ_s exactly. Hence η_s(β) may be set to any scalar; in particular choose β with η_s=1 when needed.

The extension J(β⊗q_s) at physical t_i likewise is a scalar function of t_i times Q_s(θ_i): its retained moment polynomial is the H_s formula with ω_β in place of ω_{ℓ_s} while retaining the same Λ_s recurrence, precisely reflecting the rule discarding the later first moment. The raw actual cross diagonal derivative is a fixed interpolation coefficient times v_s(i)=α_s(t_i)Q_s(θ_i) at target pivots, zero target free. Subtracting E_h therefore still gives exactly some scalar multiple of Q_s(θ_i) at each target physical label. This proves the ENTIRE true pair transfer is residuewise, including the tied diagonal part, for every β, not merely its W projection.

For pure choice β=ℓ_s the W response vanishes, J is actual v_s, and the target diagonal response is the nonzero scaling of v_s from the prior pure-channel theorem. Its nonzeros valid at these fixed roots by private source-pivot limit: R(z)=Σ_jℓ_j/[(x-ζ_j)(y-ζ_j)(z-ζ_j)] tends single-pole function when ζ_j→private source pivots; target x,y,f and source free s avoid those poles. At x, bracket [(f-x)R(f)/((s-x)R(s))-1] tends ratio with numerator (f-s)(x-ζ_P)≠0; analogous y, and free target −v_s(f_h). Combined with α_s nonzero, pure choice yields a nonzero coefficient on every target physical label at its residue. All these conditions on common poles included by finite open intersection. Scaling this β scales the entire response.

## 5. Exact joint residue rank and actual Schur conclusion

Fix θ. Let m_θ=#short physical labels of that residue. Because each group has distinct residues, exactly m_θ short sources forbidden there; each remaining source supplies one independent scalar Q_s(θ). Thus z-m_θ source dimensions. Long targets at this residue have N-1 W rows EACH (so h(N-1)), plus one diagonal row at each physical long label of this residue (D0-m_θ such rows across distinct long groups). Total target dimensions h(N-1)+D0-m_θ. Signed difference z-h(N-1)-D0 constant across residues (may be either sign).

We claim maximal possible rank for EACH block as polynomial in the actual ordered pair β parameters. Allocate eligible source columns to long targets up to each target's capacity N-1 plus its optional one diagonal row. If columns≥total target rows, take exactly capacity columns at each target; if columns≤rows, allocate all columns up to capacities (any distribution). In the selected minor set each source's β to zero at all other targets, so rank witness block diagonal over targets. At each target:
- For up to N-1 selected columns, choose η_s(β)=1. Their W responses on the first m rows are Vandermonde in the pairwise distinct Λ_s, giving independent m columns.
- If one extra column is used (capacity N), that target has a diagonal row. Take its β=ℓ_s, yielding W zero and nonzero diagonal coefficient. The W Vandermonde of all other N-1 chosen columns and this nonzero diagonal yield triangular invertible minor despite arbitrary tied diagonal responses of the other columns.
If filling all rows with only N-1 W rows and no diag, use first case. If capacity not fully used, choosing only W rows suffices. This proves a nonzero minor of size min(source count,target count) for the actual residue block. We used only actual β freedoms already proven and independent per ordered pair. No claim that tied diagonal part independent.

Same pair parameters occur in other residues, but each nonzero minor is a nonzero polynomial in the same common β coordinates; finite intersection of nonempty opens yields one actual simultaneous choice. Since blocks separate residues and difference has the same sign in all, the total rank is the exact min of total source and target counts. Thus the genuine first-order transfer from the entire true baseline combined kernel to the entire true combined cokernel attains maximal possible rank. Baseline short kernel and long cokernel above are exhaustive; short combined map has no cokernel because dim domain v=kq+Δ and target kq+s0, kernel Δ-s0; long injective. Total signed difference is uv-pq-r, also Δ(z-h(N-1)-D0). Ordinary Schur complement at genuine baseline pivots then yields maximal combined M for generic nonzero actual X perturbation, and the exact conic Gale criterion yields the original expected tangent rank by generic nonzero conic perturbation. This proves the theorem.

The equal-length interval chain argument is a concrete reusable noninteger step. Unequal chain lengths would not directly separate into the same Fourier residues; new queue or coupling needed. No universal aspect or all AOP claim from this source.
