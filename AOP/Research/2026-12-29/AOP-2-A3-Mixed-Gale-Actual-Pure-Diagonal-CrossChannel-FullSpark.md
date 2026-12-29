# Genuine pure-diagonal cross channel for the mixed a3 Gale blocks

30 December 2026 JST. Addendum to the actual cross-transfer and exact baseline rank notes:
- `AOP-2-A3-Mixed-Gale-Pole-Blocks-Actual-CrossTransfer-And-Tied-Diagonal.md`
- `AOP-2-A3-Mixed-Gale-Exact-Short-Combined-Baseline-Rank-Upper-Gate.md`

This proves a special exact choice of the tied physical coefficients producing ZERO pole quotient response and a full possible rank on target diagonal positions. It is a pairwise channel only; joint ranks across many source/target pairs are not inferred.

## 1. Source full-spark coordinate restrictions

Retain short group I_s size s0=2k+1, pole count P=k+1, and its true baseline combined kernel N_s represented by v∈V with v|I_s=0 and B_*v=ℓ_s⊗q_s. As in the preceding baseline proof, on complement J0=(all labels)\I_s the exact constraints are Y-column-weighted evaluations of the k+2 independent rational functions {1,t, Σ_j F_s(a,j)/(t−ζ_j)}. Write d_s=max(0,Δ-s0) for the actual generic kernel dimension.

On a common generic physical open, restriction of N_s to ANY subset J⊂J0 of m physical coordinate positions has rank min(m,d_s). If d_s=0 this is immediate. For m≤d_s (when d_s>0), the matrix on J0 has full row rank (k+2)q by the baseline proof. Its submatrix on J0\J also has full row rank on a nonempty open: there are at least (k+2)q remaining labels, so choose q groups of k+2, assign their actual Y rows separate standard coordinate vectors, and choose distinct generic nodes outside I_s. Independence of the rational functions gives the invertible evaluation minors as before. Given arbitrary prescribed coordinates v|J, the full-row-rank residual matrix solves the linear equations by choosing v on J0\J, proving surjectivity of coordinate restriction. If m>d_s choose a d_s-subset to obtain rank d_s. For each fixed J the desired rank conditions are nonempty opens, and every subset and short group can be included by finite intersection with all previous common physical opens. No finite search required.

## 2. Choose actual cross coefficients giving a pure diagonal cokernel response

For an ordered long target h and short source s let λ_hs be the arbitrary pole vector produced by its actual pivot-coefficient perturbation in the previous transfer note. Choose exactly λ_hs=ℓ_s (nonzero representative). This imposes unique actual γ coefficients because all entries F_h diag(g)ℓ_s nonzero on the stated open and F_h invertible. The normalized pole-space derivative then equals ℓ_s⊗q_s=B_*v_s, already in Vimage; its W quotient response T(ℓ_s⊗q_s) vanishes exactly. Its extension E_h in the target-cokernel formula equals the actual d_h(v_s), because E_h restricts to that evaluation on Vimage. Thus remaining actual target diagonal quotient is
    d_{hs}(ξ,v_s)-d_h(v_s).
No arbitrary extension ambiguity remains.

Write physical source free node s=t_{f_s} and target free node f=t_{f_h}. In a target pivot pair with nodes x=t_{i_a}, y=t_{j_a}, put the (generally rational) function
    R(z)=Σ_{j=1}^P (ℓ_s)_j /[(x-ζ_j)(y-ζ_j)(z-ζ_j)].
The equality λ_hs=ℓ_s is equivalently C_{hs}ℓ_s=F_hℓ_s. In this row a it says
    ξ_a (s-x)(s-y) R(s) = (f-x)(f-y) R(f).
Hence the physical free coefficient derivative is exactly
    ξ_a = (f-x)(f-y) R(f)/[(s-x)(s-y) R(s)].
Here s,f,x,y pairwise distinct actual nodes, and R(s) nonzero is the existing nonzero condition on the cross row. For generic target-pivot/free choices R(f) is also nonzero (not needed to divide). The free target label f_h has no U_s derivative so its diagonal quotient is exactly -v_s(f_h).

At target pivot x the actual cross derivative of U_s is ξ_a(s-y)/(y-x), whereas baseline U_h coefficient is (f-y)/(y-x). Their difference times v_s(i_a) equals
    (f-y)/(y-x) · [ (f-x)R(f)/((s-x)R(s)) - 1 ] · v_s(i_a).
At pivot y the derivative minus baseline is similarly
    (f-x)/(x-y) · [ (f-y)R(f)/((s-y)R(s)) - 1 ] · v_s(j_a).
These are ordinary interpolation coefficients from the actual two-pivot chart, not formal independent rows. The signs agree with the original - (t_f-t_i)/(t_j-t_i) second-pivot expression.

Every coefficient multiplying v_s on the entire I_h is generically nonzero. For the first pivot bracket, as f varies away from the fixed s,x,y and poles, the rational function (f-x)R(f) is nonconstant: choose any j with (ℓ_s)_j ≠0; its residue at ζ_j is (ζ_j-x)(ℓ_s)_j /[(x-ζ_j)(y-ζ_j)], nonzero. Distinct poles prevent cancellation. Thus its value is not identically equal to the fixed (s-x)R(s). The same reasoning applies to (f-y)R(f). All these conditions are nonempty opens in the shared physical nodes and poles, since source line ℓ_s depends only on source group nodes and poles; keeping those, and the target pivot pair, fixed while varying the distinct target free f suffices to establish each nonzero function. The finite intersections with all previous parameter opens remain nonempty. No claim of independently setting f differently per pivot: this is a common nonzero-open argument.

Therefore this exact physical pair transfer in the target combined cokernel W⊕C^{I_h} is
    v_s ↦ (0, D_{hs} (v_s|_{I_h})),
where D_{hs} is an invertible diagonal matrix of the explicit actual coefficients above. As N_s is full-spark on all complement positions and I_h disjoint from I_s within the X partition, this pure-diagonal map has rank min(d_s,2k+3). Multiplying the chosen coefficients by an arbitrary scalar multiplies this response and preserves zero pole quotient.

## 3. Limits

The pair channel supplements the arbitrary pole-space λ channel because the special direction λ=ℓ_s gives no W response but genuine diagonal leakage. At most one scalar multiple of this pure direction is independently chosen per pair. For a general λ the diagonal component remains tied to its actual coefficients; the existence of this special channel does not make arbitrary pairs of pole and diagonal maps available.

The same actual source v_s is used for all targets, and each target may receive many correlated source subspaces. Pairwise full-spark and nonzero coefficients alone do not prove joint block-rank min(source count,target count). That remains the needed final mixed transfer theorem. This is a genuine exact local arbitrary-size channel, not an AOP closure or a finite rank test.
