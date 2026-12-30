# Typed base donor rational pole basis: removes L≤n, all large donor ratios

30 December 2026 JST. Immutable addendum to `AOP-2-PairedPolynomial-GlobalLiteralFilledBaseDonors-UnboundedResidualBridge.md`. Correct precise physical modification: instead of coalescing ALL low groups to same source product P, coalesce only within each of finitely many chosen base types and one residual type. The number of base types can be arbitrary; actual right-side global paired-poly pole-stack dominance permits many more poles than the polynomial degree of an individual left pair. This removes the old artificial L=k+p≤n restriction. No lower-ratio/all AOP claim.

## 1. Finite theorem and typed actual left coefficients

Keep all dimensions and gates of previous theorem, except replace L=k+p≤n by
    k≥2 arbitrary integer, 3≤p≤n, L=k+p.
The actual pole-stack gate (L−1)K≤(d+2)f remains REQUIRED. Need z0=z−kh>0, q0=Q−kE>0, residual width-p cone (or same orientation), etc. No unbounded free E matrix assumption.

At the high-rank nonzero-minor witness, coalesce each base donor type ℓ=1,...,k to an n-node pattern with monic polynomial P_ℓ(t), identical across high targets for that type. All z0 remaining donors coalesce to a common n-node pattern with monic P_*(t). High target groups coalesce to H(t) degree n+1 with distinct roots t_p, p=1,...,n+1. The source polynomials P_1,...,P_k,P_* have pairwise disjoint simple roots, all disjoint from H. Set N_{H,j}=1 for each base donor j of type ℓ into its single own high H, zero into all others. All actual high pairs can freely choose N of degree≤n−1, independently of the separate actual cyclic low→low routing; this is the original true left free-row chart. For remaining donors j, set
    N_{H,j}(t)=Σ_{u=1}^p B_u(H,j) t^{u−1},
with arbitrary independent p left scalar matrices B_u between h targets and z0 sources, degree≤p−1≤n−1.

In actual high pole formula the effective right moment map for a base type at its assigned target is the sum of the L raw maps M_ζ with coefficients
    v_ℓ(ζ)=1/(P_ℓ(ζ)H(ζ)).
For residual polynomial basis t^{u−1}, coefficients v^*_u(ζ)=ζ^{u−1}/(P_*(ζ)H(ζ)), multiplied by B_u(H,j). These k+p rational functions are linearly independent. Indeed multiply any relation by H and inspect a private simple root of each P_ℓ: its unique residue comes from v_ℓ and is nonzero, forcing that coefficient zero. Then remaining numerator Σ a_u t^{u−1} vanishes, all zero. Hence choose exactly L distinct poles ζ_l avoiding all source/high nodes with invertible L×L evaluation matrix of these functions. Proof elementary greedy evaluation: any nonzero linear combination rational function has nonzero value outside finitely many forbidden points, so choose a new row increasing rank until L. This condition is nonempty open in node/pole patterns. Choose these poles fixed afterward.

The independently arbitrary L raw paired-poly M_ζ matrices (actual stack gate) therefore induce equally independently arbitrary k effective base maps and p effective residual maps, by the invertible scalar change of pole basis. This is NOT prescribing >n free values of one polynomial N. Each base donor uses fixed constant N and different source denominator P_ℓ; each residual donor uses p≤n legal coefficients. Common physical Qphys(t_i)=Σ 1/(t_i−ζ_l) exactly as before. High literal rows are still the same genuine divided polynomials J on each actual donor type, tied to their actual N.

## 2. Literal full base image with P1,P2 exact coprime differences

Select P_1 monic degree n, simple roots avoiding0; choose P_2=P_1+ε t for nonzero generic ε. Then P2 monic, simple roots generic, and no common root with P1 (would be 0); choose both avoid the high H roots. Other source types arbitrary disjoint simple roots. For high position s=t_p the literal multiplier for base ℓ, since N=1, is exactly
    J_{ℓ,p}(t)=[P_ℓ(t)−P_ℓ(s)]/[P_ℓ(s)(t−s)].
It has degree n−1, leading nonzero. Scaled numerators P_2(s)J_{2,p}(t) and P_1(s) J_{1,p}(t) differ by the nonzero constant ε because P2−P1=ε t. Consequently J1,J2 coprime for EVERY high node, including repeated evaluation derivative t=s and infinity. Thus base literal projection of [A1...Ak], on k copies of R and shared V_p≅Poly_d, is onto exactly as before by pair polynomial multiplication syzygies, d≥n−2. The high scalar X at each position supports same V_p and has coefficient identification in the coalescent limit.

Choose independent effective k moment maps to make base combined map T injective on its literal kernel (kE≤Q). Its image identical for each high target, common quotient q0, pure moment summand onto quotient. Residual effective p moment maps arbitrary independently, so after quotient their maps R→W0 are arbitrary even with true literal residual J for t^{u−1} fixed. B_u matrices independent across residual source/target groups. Generic width-p contraction maximal under cone, total rank min(zE,hQ), just as in parent. Only high-rank witness requires coalescence by type; all squared baseline low E rows and cyclic derivatives exhaust common U_p reserves on their own nonempty rank-open with actual distinct generic nodes. The same abstract constrained scalar X support space includes this coalescent high witness, so move nodes to all distinct, intersect low rank opens, and release X supports to invoke actual global joint pole dominance. The true aggregate high top-diagonal cancellation and limiting physical conormal proof unchanged. This handles arbitrarily many finite donor types and pole count under the actual stack gate, not by pretending independent free polynomials of degree≥n.

## 3. Continuous arbitrary-denominator entire upper donor-ratio region

Fix a≥2n≥6,n≥3 and choose p=3. For each fixed k≥2 the prior interval (k+1/β_3,k+β_3) remains valid now WITHOUT L≤n. The stack gate is automatic eventually on its compact subintervals: (L−1) K/c→(k+2)/(1+λ), and A f/c→A(λ−1)/(λ+1), so require k+2<A(λ−1). Here A=d+2≥n≥3 and λ>k+(3−sqrt5)/2. For k≥2,
    A(λ−1) > 3(k−1+(3−sqrt5)/2)
      =3k+(3−3sqrt5)/2
      > k+2
(the last strict inequality at k=2 is 2k>(1+3sqrt5)/2≈3.854, increasing for larger k). Every other finite gate eventually holds uniformly on compact subintervals as before. Adjacent k intervals overlap since β_3−1/β_3=√5>1. Thus the entire interval
    λ > 2+(3−sqrt5)/2
is now covered for every fixed a≥2n≥6,n≥3, all sufficiently large integer b,c uniformly on ANY FIXED compact subinterval, both critical ranks, hence all ranks. No denominator or residue constraint, no upper λ restriction. This is stronger than the old finite L family and no longer needs L=n Grassmann augmentation. It does not assert one uniform threshold when λ diverges, nor λ≤2+(3−sqrt5)/2.