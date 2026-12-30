# Three-pole unequal mixed a3 repair: actual tall left pencil and all-literal rank

30 December 2026 JST. This theorem replaces the potentially large residual pole count p=min(R,ceil(R/S)+1) in the previous full all-literal mixed Fourier theorem by just THREE poles after one fewer base channel, when k0>=1 and H0>0. It uses a genuine normalized two-scale Q-channel limit and a physical W-only quotient, not a freely assumed pencil. All original literal rows are included via the already frozen modewise-active torus and bin proof. It does not cover k0=0, H0=0 (earlier route may apply), missing target-array/left redundancy, or arbitrary a3 ratios.

## 1. Exact scope

Use the same actual mixed Gale/unequal-chain notation and first hypotheses as `AOP-2-A3-CoprimeNonperiodicMixedRank-TorusActiveKernel-AllLiteralBins.md` and its general-gcd addendum:
    b,c<=r<=2b,2c; p0=r-b=ku+h, u=2b-r, k>=1,0<h<u;
    q0=r-c, v=2c-r; kq0<v<(k+1)q0; Δ=v-kq0;
    q0=NΔ+R, N>=1,0<R<Δ; s=Δ-R;
    z=u-h=h(N-1)+m, 1<=m<=h.
    ℓ0=2k+1, ℓ1=2k+3, P=k+1,L=P+2;
    D0=(L-1)N+1,D1=D0+L-1, r=ℓ0z+ℓ1h=D0s+D1R.
    k0=floor(s/R), S=s-k0R>0, H0=h-m-k0m.
    B0=k(3P-1), D=ℓ1((N+1)B0+P).

Assume
    k0>=1, H0>0, S>=ℓ1, r>ℓ0+ℓ1,
    z>=m(ℓ1+k0+2), z>=m(ℓ1-1)+D, z>D.
If H0R>=mS, no additional literal bin budget needed in this theorem. Otherwise define
    m_A=ceil(H0R/S), d_A=m_A S-H0R, t=m-m_A,
and assume hℓ1>=d_A+(t+2)ℓ1 as before.
Then true expected original tangent rank at the literal r follows, both signs. No gcd or primitive-period bound; no p<=D0 gate. D0>=4 automatically (k>=1,N>=1), enough for the three distinct common-q branch limits below.

Exact inherited tools: actual global W-kernel/last moment dominance, private-source-pole left freedom preserving all literal rows, target full literal array freedom from rotating contiguous source groups, cyclic weighted resolvent positive exponent convention, ordinary nested actual tangent Schur, and the modewise active kernel torus+physical literal bins. All require the original actual conic Gale charts and their nonempty rank opens.

## 2. Consume one fewer base pole: one scalar per long site plus a sparse second

Choose the mechanical long-index set J={floor(nR/S):0<=n<S}. Arrange long chains each followed by k0 or k0+1 short chains, latter exactly on J. Actual long-start gaps remain G0=D1+k0D0 and G0+D0, independent of how many base rows we presently consume. gcd(G0,D0)=1. Use k1=k0−1 base left channel maps into disjoint m-dimensional W output blocks, imposing their common segment polynomial factor F_base(X) of degree k1. This consumes k1 m R independent W rows. In each remaining polynomial segment there is now one vector a_j (all R sites) plus an extra coefficient vector b_j only at j∈J, giving physical evaluation
    F(t_i)=F_base(t_i^{-D0}) Σ_j t_i^{-e_j-D1}(a_j+t_i^{-D0}b_j),
with b_j=0 off J. The remaining W output left dimension is
    h-m-k1 m=H0+m=:H.
The projected actual short/long-coker right channel at extra pole ξ uses the true segment evaluation a_j+ξ^{-D0}b_j, times common nonzero F_base(ξ^{-D0}), coupled by the weighted-cycle resolvent of the ORIGINAL full gaps (G0,G0+D0). Every column factor that depends on e_j has been kept in that resolvent; ξ^{-D1} and other nonzero common scalars can be absorbed into left maps.

## 3. Two poles realize a genuine tall left linear pencil

Choose two extra poles ξ_1,ξ_2 with common q=ξ_i^{D0} nonzero, distinct branches, off physical/baseline poles and forbidden base inverse powers. Since gcd(G0,D0)=1 their u_i=ξ_i^{G0} distinct. The exact weighted shift T(q)=S_cyc diag(weights q on J,1 elsewhere) has eigenvalues τ^R=q^S, positive left eigenrows f_τ(j)=τ^j/q^{number of preceding selected sites}. The two right resolvents share this eigenbasis, and after a nonzero scalar row factor K(τ) clearing their two reciprocal denominators, the arbitrary joint left coefficient matrices realize ANY H-by-m linear pencil P1(τ). Both segment evaluation vectors are the same (a_j+q^{-1}b_j).

Partition the m left input columns into H0 balanced nonnegative lengths l_i (sum m, each floor(m/H0) or ceil(m/H0), i=1,...,H0). Allocate l_i+1 output rows to block i, totaling H=m+H0. In block i take the l_i pencil columns
    e_{j+1}−τ e_j,   0<=j<l_i.
This is full column at every τ. Its one-dimensional row cokernel is represented by
    L_i(τ)=(1,τ,...,τ^{l_i}).
If l_i=0 this is one empty-row-block quotient with L_i=1. The entire W1 rank is mR, because all R eigenvalues independently see the full-column P1 and the full-length segment vector Fourier transform invertible. Its kernel is exactly
    a_j=−q^{-1}b_j for every j (b_j=0 off J).
On this kernel the physical literal polynomial is therefore
    F_base(t_i^{-D0})(t_i^{-D0}−q^{-1}) Σ_{j∈J} b_j t_i^{-e_j-D1}.
Both leading scalar factors are nonzero at every physical label by pole choice. This is the same remaining scalar exponent set and active-support structure as in the earlier full literal-bin theorem. The W1-only missing quotient has H0 rows per eigenvalue.

## 4. Third actual pole in a normalized finite limit into the quotient

Choose a third branch ξ_* with ξ_*^{D0}=q, distinct from the first two and off all forbidden physical/baseline poles (D0>=4 and generic q). Consider a new actual extra pole ξ_3 tending to ξ_* with ξ_3^{D0}≠q. On the EXACT W1 kernel its segment evaluation is
    (ξ_3^{-D0}−q^{-1}) b_j.
For the independent left coefficient matrix of this channel choose A3/(ξ_3^{-D0}−q^{-1}), with A3 arbitrary H-by-m. At any actual finite nonzero distance this is an allowed finite matrix. Restricting to W1 kernel cancels the scalar exactly. At the limit ξ_3→ξ_* the right resolvent has the SAME T(q), common eigenbasis and nonzero reciprocal denominators as the first two. Consequently, after the W1 row normalization K(τ) and exact cokernel projection L_i(τ), this normalized channel limits to
    L_i(τ) A3 · Σ_{j∈J} f_τ(j) b_j
times a nonzero scalar depending only on τ (from the common reciprocal factor K(τ)τ/(1-u_*τ) and already absorbed pole/base scalars). It can be dropped by invertible output row scaling. There is no Woodbury or approximate equality of different weighted cycles at a finite pole: equality of T occurs only in this explicitly normalized limit. The final witness will use a generic finite pole tuple, via a nonzero rank minor.

Since the rows of A3 in block i are independent arbitrary left forms, L_i(τ)A3 is an arbitrary row vector polynomial of degree<=l_i, independently across i. Thus the exact limiting projected W2 map on sparse b support is polynomial convolution modulo τ^R−q^S, with row i allowing shifts d=0,...,l_i. We next prove its maximal rank including restrictions on the first m_A and m_A−1 columns.

## 5. Row-dependent cyclic convolution rank by determinant and Hall

Let p_i=l_i+1, so p_min<=p_i<=p_min+1 and Σ_i p_i=m+H0. If p_min>=R, modulo τ^R−q^S all R shift coefficients are independently realizable in each row (use shifts 0..R-1), and every target row has all selected positions as neighbors. Full generic rank follows from the uniform convolution determinant lemma. Otherwise p_max<=R, and we use the following generalization of that lemma.

Every structurally matchable square minor of this row-dependent generic convolution is nonzero. To see this, give source coordinates x=j+φ_c with distinct tiny positive φ_c. If both row-window lengths occur and short length p_min=h', give targets with short window offsets θ_i close to 1 from below (e.g. (0.9,0.95)), long window offsets θ_i in (0.05,0.1); source offsets in (0,0.01). Distinct offsets within each family. Valid d for the short row are 0..h'-1, and for long row 0..h'. For either row type an allowed lifted displacement Δ=d+θ_i−φ_c lies in one COMMON numeric interval (0,h'+0.2), and conversely any such displacement is allowed: d=-1 or lower is negative; next forbidden shift for short gives d=h', displacement>h'+0.8; for long d=h'+1, displacement>h'+1.04. All larger forbidden shifts likewise excluded. If only one window length occurs, take all target offsets small and the standard uniform interval.

Now minimize total ΣΔ² among matchings of a chosen square submatrix. Periodic crossing exchange preserves the common displacement bounds, hence both row-specific allowed edges; strict convex cost decreases. Thus order-preserving periodic matching. Its unique cyclic shift is determined by total winding, and identical variable monomial (in independent row/column/shift coefficients) fixes total Σd and hence winding and cost. The extremal monomial occurs exactly once. This is the same rigorous noncrossing determinant argument as the uniform lemma, with the explicit common interval ensuring its hypothesis despite row-dependent degree. Thus generic rank equals structural maximum matching.

For any subset I of selected start sites J, split into consecutive components of the union of forward p_min intervals. If this union fills the circle, every row sees all sites and Hall is immediate. Otherwise cut at a missing site. In each component with n selected starts, the span from first to last is at least floor((n−1)ρ), ρ=R/S, by mechanical J discrepancy. The row-i interval union covers at least this span plus p_i. Different components do not overlap for any row: gaps between contributing starts from different components exceed p_min, and p_i<=p_min+1 (at equality they can be adjacent but not overlap). Summing over rows and components yields neighbor count at least
    Σ_components [H0 floor((n−1)ρ)+m+H0]
        >= Σ_components [H0 ρ(n−1)+m].
(The same bound holds if one row p_max=R and interval components meet at the circular cut: any gap separating p_min components is at least R in that case, so only one component; full-row neighbor bound truncation at R harmless. More directly if p_min=R−1 then either |I|=1, when formula exact, or distinct starts cover all R, the earlier trivial case.)

If m<=H0ρ, this is >=m|I|; Hall gives injection of all m-copy source columns. If m>=H0ρ, this is >=H0ρ|I|. The reverse Hall complement proof from the uniform lemma gives full row for m_A=ceil(H0ρ) active columns (m_A<=m). It also gives direct Hall injection of m_A−1 copies because m_A−1<=H0ρ. These conclusions use neighbor counts per output-copy row (each row now has its own interval). Hence for mS<H0R the derivative W2 is injective; for equality it is both. For mS>=H0R choose active first m_A columns, set all other A3 columns zero, and on the active ones choose generic independent polynomial rows so full row and earlier-coordinate injection hold simultaneously. (The pencil P1 still used ALL m columns; its kernel b splits independently by these chosen active/inactive coefficient coordinates.) The remaining active kernel dimension is exactly d_A=m_A S−H0R, and projection to its last active coordinate injective as before.

## 6. Complete literal rank, arbitrary gcd, with modewise torus

When W2 injects all b variables, the stacked rank is already column-full and no literal repair needed. Otherwise use the same arbitrary-gcd torus active proof as in the frozen addendum. Its hypotheses are only global active full row, earlier-coordinate injectivity, mechanical J, and independent row polynomial coefficient realizability; all were proved in §5, now with row degrees l_i. The period modes of the actual weighted eigenbasis remain true, dimensions identical, so global active rank implies each mode active rank, and d_A/G integer for G=gcd(R,S).

Under q'=qλ^R and τ'=τλ^S the row polynomial coefficients can be changed to their composed P1/P2 polynomials at λ^{-S}τ', preserving the two-pole linear pencil and each row degree l_i. Specifically choose P1'(τ')=P1(λ^{-S}τ'); its left quotient vectors are L_i(λ^{-S}τ'), and independent A3 row coefficients realize any desired composed row polynomial. The third branch ξ_* is deformed to a distinct third q' branch. Therefore the normalized limiting W2 map has the SAME torus diagonal input scaling on selected b_j, with repeated weights distinct within each primitive mode. The prior exact Laurent determinant argument gives full evaluation rank of the last active scalar coordinate at ANY d_A consecutive target labels (d_A/G per mode). Its physical polynomial has the additional nonzero row factor t_i^{-D0}−q'^{-1}, harmless. No new source or target coefficient assumption.

Use precisely the earlier physical literal-bin algorithm, with t=m−m_A inactive coords and hℓ1>=d_A+(t+2)ℓ1, interspersed actual contiguous free-first source and target groups. Source rows specialize to one inactive covector per bin, target rows arbitrary on their individual labels by rotating-source array theorem. The active interval uses exactly d_A target labels and the consecutive-mode rank just proved. Other bins each contribute ordinary consecutive-root Vandermonde full rank (row-full counts all literal labels; column-full fills exact capacities and can discard extras). This gives stacked W2+ALL literal rank min(H0R+r,m S) on W1 kernel. The nongeneric source-coordinate assignment is only a nonzero-rank witness in the full parameter product, extends to actual generic full-coordinate rank open as previously proved. Adding k1 m R base rows and mR W1 rank gives exact max min((h−m)R+r,m s) for the original W-kernel stack.

## 7. Return from normalized pole and pencil to genuinely actual channels

First at the right witness parameters of §6, choose a FINITE ξ_3 sufficiently near the third branch, with all denominators nonzero and ξ_3^{-D0}−q^{-1}≠0. The normalized projected W2+literal rank minor on W1 kernel remains nonzero by its proved limiting value. The coefficient A3 divided by that difference is finite, possibly large but allowed. Then choose small generic coefficient ε multiplying this third channel in W1+ε W2. The row-space complement of W1 has exactly the actual kernel/cokernel described in §§3-4; ordinary Schur on a W1 rank minor (and baseline literal maps) transfers the stacked rank in §6 to the genuine finite combined W derivative + literal map. In the column orientation, derivative into W-only coker injects the literal-free W1 kernel; in row orientation the literal rows on W1 kernel are onto, and this derivative onto the remaining W cokernel. These follow from the stacked max rank exactly as in prior Schur lemma. No need to treat large normalized third coefficient as a physical blow-up; ε chosen afterward is finite generic.

The right construction used a common-q pair and a near-third branch only to exhibit a nonzero maximal minor with arbitrary left coefficients and literal arrays. The nonzero-rank open in the FULL independent pole/left/coordinate product therefore meets generic jointly chosen finite extra poles, where the actual left freedom theorem applies. Total extra pole count is k1+3=k0+2, so the stated z budget suffices. The target all-array degree theorem applies with this same physical group order (distinct contiguous source rotations, free first) and z conditions. Realize true target literal arrays first, then true left channels by pure additions in their literal-preserving kernel, scale those additions to dominate actual derivative background. All actual source/target rank charts and conic assumptions retained. The original nested Q and free-X Schur and conic Gale equivalence now give actual expected tangent rank min(3bc,r(b+c+1)).

This is an exact three-channel replacement of the previous p-channel bound within the given k0>=1,H0>0 scope, including arbitrarily small S/R allowed by the other genuine gates. It does not establish full min3 classification, and no finite parameter rank scan was used.
