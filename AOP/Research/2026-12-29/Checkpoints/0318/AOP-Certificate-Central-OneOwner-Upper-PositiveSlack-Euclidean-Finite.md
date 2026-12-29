# Central one-owner strict upper mixed states: bounded gate-preserving reduction

This is the upper analogue of the central lower Euclidean reduction. It is a mathematical finite reduction with a literal terminal mixed-rank obligation, not a proof that all terminal seeds have full rank.

Let C=w−1≥1. Use one genuine owner, inclusive B/A counts P,Q, exact upper excess e with 1≤e<C, so T=C−e>0:
   M n m=P m+Q n+T,
   2≤P/n,Q/m≤M−2,
   H_B=(M−1)n−P≥T, H_A=(M−1)m−Q≥T.
If e≥C, the T0 reduction is already available under its physical packet gates; this note treats positive T. Assume the actual projected packet rank for the lesser natural density, which is available as previously proved for every core M≥3.

Exact zero-owner peels with smaller-width threshold T preserve central densities and H gates by the same formulas as the lower Euclidean proof: for n>m choose q=m/gcd(Q,m), n1=n−q, u=M−Q/m. Residual P1=u n1−T/m, H_B1=(Q/m−1)n1+T/m. A zero-owner block has exactly full expected rank. If m large compared T, density lower by integrality and H_B1≥T whenever n1≥T (indeed ≥T when n1≥T−1). For bounded m use the exact peel while n1≥T, where u−2≥1/m yields density≥2. If n=m then n|T, already bounded.

If both widths are large and this gate fails, necessarily gcd(Q,m)=1, n=m+δ, 1≤δ≤T−2; otherwise q≤m/2 leaves large n1. If gcd(P,n)≥2 the alternate B peel leaves large width and preserves gates. The remaining primitive case has
   Qδ+T=h m, P=((Mδ−h)n+T)/δ,
   ρ=M−h/δ ∈[2,M−2],
by the exact congruence and central densities for m,n>T.

Choose l inverse of Q modm, 1≤l<m. Set zero-owner A block width n0=l, with B count P0=ceil((M−Q/m)n0). Its exact expected EXCESS is1, so its genuine projected rank is full. The allocation is feasible: its density is in [2,M−1], and the residual n1=n−l is positive and large with inclusive P1≥1 as below. The owner residual keeps upper excess e1=e−1≥0, T'=T+1, and
   T l'−δ=z m, l'=m−l, 1≤z≤T−1,
   n1=δ+l'=(z m+δ T')/T,
   P1=ρ n1+z/δ,     V=M m−Q=ρ m+T/δ.
The congruence uses Ql'≡−1; positivity of z follows δ<T≤m and l'≥1; the upper z<T follows l'≤m−1. Its gcd g0=gcd(z,T) divides δ. This exact arithmetic shows central residual densities P1/n1∈[2,M−2] and unchanged Q/m, and both widths large initially so H gates≥T'.

Perform exact full-width zero-owner peels on the paired vectors x=(n1,P1), y=(m,V) by subtracting the smaller from the larger, following the subtractive Euclidean algorithm on leading coefficients z,T. This is precisely the earlier lower Euclidean arithmetic proof with denominator T and terminal numerator parameter T'=T+1: width=(c m+ℓ δT')/T and second coordinate=ρ width+c/δ, the integer determinant of leading/auxiliary coefficients is −T, all |ℓ|≤T, and for m>T(2 C(C+1)+C+2)+3C (a deliberately coarse bound) all nonzero-leading widths and their ordering remain large and correct. The exact peels have zero-owner full directional ranks, and preserve density and H≥T' gates in the owner block (density≥2, large smaller width, integer counts); the owner block stays upper/perfect with e1≥0. At the equal-leading final subtraction the small width is δT'/g0, with exact central density ρ or M−ρ and its H gate at least this width ≥T'. The other block is unchanged. Thus even the last subtraction is valid, not a forced defective owner seed. Small-width exact peels then bound both widths by a function of C, as in the lower proof.

Every removed strip is genuinely full, either perfect or upper by1, and the residual owner state is upper/perfect only. If the bounded residual owner seed is actually full, the original state is full by the common genuine rank-opens on each actual A/B split. There is no illicit combination of lower and upper strips. The result removes the unbounded primitive thin families for every strictly positive upper slack; the perfect e=0 case still lacks the allowed one-unit upper strip without a compensating relative repair. Terminal rank verification and pure global integration remain distinct obligations. No Lean or priority claim.
