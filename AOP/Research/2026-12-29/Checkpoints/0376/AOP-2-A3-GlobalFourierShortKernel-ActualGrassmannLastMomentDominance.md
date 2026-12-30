# Global mixed a3 Fourier short-kernel Grassmann freedom and last moment

30 December 2026 JST. Structural advance for unequal Fourier chains without splitting sources/targets into bounded same-sign components. This does not solve the actual combined diagonal+extra-Q derivative. Uses the exact approved mixed W transfer coefficients and distinct Λ_s from the earlier a3 Fourier chain sources.

## 1. Exact matrix setting

Use previous mixed Gale dimensions and true unequal chain setup. There are h long X targets, z short X sources, N-block short Y chains and N+1-block long Y chains, with
    z=h(N−1)+m,   1≤m≤h, N≥1.
For fixed generic baseline poles, the exact previous W-transfer coefficient matrices on each chain have columns `η_{H,s}(1,Λ_s,...)` in target H block, same scalar η across all chains; actual X pair β choices can realize arbitrary η independently (see `AOP-2-A3-Both-Noninteger-Gale-UnequalFourierChains-Actual-UpperGates.md`, prior mixed source), while Λ_s pairwise distinct from the common open. No independent choices of Λ_s needed here; fix any distinct allowed Λ_s. Write D=diag(Λ_s) on source coords C^z. Then short W map
    A_-: C^z→C^{h(N−1)}
has rows η_H D^q, H=1..h, q=0,...,N−2. Long W map A_+ adds rows η_H D^{N−1}, grouped as extra C^h. We claim there is a generic rank-open with A_- full row, A_+ full column, with a dominant parameter map onto generic m-plane K_A=ker A_- and arbitrary generic injective last-shift map
    L_A:K_A→C^h,   L_A(v)=(η_H D^{N−1}v)_H.
In particular the true long W missing quotient Coker A_+ identifies with C^h/L_A(K_A), dim h−m. This is a genuine global generic-plane choice, not independent component line assumption.

## 2. Actual Grassmann dominance of short kernel

For N=1, A_- empty, z=m, K_A=C^z forced entire, L_A just η arbitrary, claim immediate. For N≥2, choose sparse witness for actual η_H rows: m disjoint source groups of size N, and h−m groups size N−1 (total mN+(h−m)(N−1)=z); each η_H supported with all entries nonzero exactly one group. On a size N−1 group its N−1 shift rows form full square weighted Vandermonde, no kernel. On a size N group lower N−1 shifts independent, kernel line κ with ALL N coordinates nonzero (delete any column yields square Vandermonde). Thus A_- full row, K_A direct sum m such lines. Its shifts D^0 K_A,...,D^{N−1}K_A independent: within each size N group the nonzero-support line shifts give square Vandermonde; groups disjoint. In particular ≤N−2 shifts independent. Long A_+ full col at witness also.

On the actual full A_- rank chart, row span S is z−m plane and K_A=S^⊥. Vary one η_H arbitrarily; derivatives of its N−1 row vectors to quotient C^z/S give
    δη_H ↦ (D^q δη_H mod S)_{q=0..N−2}.
Dual of this linear map is sum of D^q K_A, injective exactly by above shift independence at sparse witness. Thus onto for every H, independent row variations; all row vectors basis S so differential to Grassmannian onto. Characteristic-zero dominance follows (surj differential at smooth chart). Hence K_A generic m-planes can be realized by actual η rows, and generic K_A have full shift independence up to N−1 by the same nonempty Grassmann rank-open of sparse witness. This is not assumption arbitrary abstract W subspace. Similar actual tangent replacement to prior paired-poly scalar right Grassmann lemma.

## 3. Last moment arbitrary jointly with kernel

Fix a generic K_A with full D^0..D^{N−1}K_A independent. The allowable η_H ensuring K_A⊂ker A_- are exactly covectors annihilating W_lower=Σ_{q=0}^{N−2} D^q K_A. Because W_lower∩D^{N−1}K_A=0, restriction η_H D^{N−1}|K_A is independently ANY covector on K_A. Thus the map from allowable η tuples to L_A∈Hom(K_A,C^h) is linear surjective. Need retain A_- true full rank: for generic K_A this is a nonempty open in allowable η fiber by dominance of previous section (some η realizes exact kernel). More explicitly choose generic K_A chart, solve lower row annihilation, then rank minor full is a nonzero polynomial in allowable affine coordinates for a nonempty generic base open. Hence rank-open meets any generic L_A nonempty open by linear surjectivity/irreducibility. Choose injective L_A (possible m≤h) and A_- full rank. A_+ then injective because its kernel is ker L_A∩K_A=0, and output quotient exact
    Coker A_+ ≅ C^h/L_A(K_A):
subtract a source solution to lower block equation (surj A_-), remaining last block coordinate unique modulo L_A(K_A). This proof uses actual last moment, not independent generic W-space approximations.

Thus one may assume generic K_A and independent generic L_A and common Coker A_+ in further rank-open witnesses; any such generic choices are genuinely induced by actual η and fixed distinct Λ_s. This extends previous fixed disjoint components' kernel-line/cokernel-plane construction to global arbitrary mixed grouping, including m with unbounded denominators.

## 4. Remaining actual diagonal/extra-Q obstacle

For a baseline W-kernel residual, short-chain variable vectors each lie in K_A; choosing basis gives vector-valued R(t) of m polynomials over short-chain starts. A given source s has actual physical v_s(t_i)=α_s(t_i) ℓ_s·R(t_i), where ℓ_s is s-th coordinate row of K_A basis. Literal source diagonal requires its scalar ℓ_s·R vanishing at all its own physical labels. Target literal rows in general involve actual coupled linear combinations of different ℓ_s·R with β/η coefficient functions. Unlike old m disjoint kernel-line components, one target diagonal vanishing does NOT force every attached source's v_s to vanish at that target's pivot. For extra Q pole approaching that pivot, both J_hs pole and B_z v_s physical evaluation pole can contribute; earlier localization with removable B_z limit only applies when v_s(x)=0. Opposite-target collateral from regular J times singular B also cannot be dropped. Therefore this global K_A dominance alone gives neither full literal rank nor maximal coupled extra-Q derivative; it is a structural tool for tackling arbitrary mixed signs and denominator size next. No all-a3 closure asserted.