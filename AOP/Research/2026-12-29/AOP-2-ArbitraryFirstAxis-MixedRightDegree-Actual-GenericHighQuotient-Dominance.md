# Arbitrary-a mixed right degree: generic high interpolation quotient dominance

30 December 2026 JST. Exact auxiliary lemma for fractional polynomial-Gale ranks where the earlier independent short coefficient-space gate may fail. It concerns ONLY actual high interpolation quotient freedom; no independence of that quotient and arbitrary low E maps, no mixed-rank closure.

Fix pairwise distinct physical t_i, r labels and primal width c, integer d≥0. Suppose
    r=(d+1)c+w,   0<w<c,   K=c-w.
This is exactly the mixed right degree regime of the prior sources: degree≤d primal interpolation E_lower has c(d+1) columns and r rows, expected injective, left cokernel dual dim w; degree≤d+1 interpolation has expected kernel dim K. Use actual primal B∈Mat(c,r), nonzero columns b_i, B full row rank. Define E_lower rows as b_iᵀ evaluation of C^c-vector polynomials at t_i. Let D=diag(t_i).

Claim: for any fixed distinct t_i, the map from actual B on the full-rank interpolation open to the w-plane Z=ker E_lowerᵀ⊂C^r is dominant onto Grass(w,C^r). The generic high quotient Z0:C^r/im E_lower may therefore be chosen generic, with all actual degree d+1 interpolation/primal rank opens retained simultaneously.

To prescribe a plane Z, each of the c coordinate columns of Bᵀ must be in
    E(Z)=ker [Zmat, D Zmat, ..., D^d Zmat]ᵀ,
where Zmat any basis of Z. This exactly says all z∈Z annihilate every row-stack column (D^j b^{(k)}), 0≤j≤d. Thus Z⊂ker E_lowerᵀ, equality whenever E_lower rank c(d+1).

There is a concrete witness of both the generic shifted-plane maximal rank and that equality. Partition the r actual labels into c groups, w of size d+2 and c-w of size d+1. Choose primal b_i=the standard coordinate vector of its group. Lower interpolation is grouped Vandermonde with each degree≤d scalar polynomial; full column rank c(d+1). In a high group size d+2 its left relation is a unique line κ_g with all entries nonzero (any d+1 evaluation rows independent by distinct t), and low group has no relation. Thus Z consists of w disjoint-support lines κ_g. The shifted columns κ_g,Dκ_g,...,D^dκ_g are independent by Vandermonde on d+2 distinct nodes and nonzero scalars, and distinct groups disjoint. Therefore [Z,DZ,...,D^d Z] has maximal rank w(d+1) at this precise physical witness.

On the Grassmann neighborhood where this rank remains full, E(Z) has constant dimension
    r-w(d+1)=c+dK ≥ c.
Choose a rational basis of E(Z) on a nonzero pivot-chart. The c actual columns Bᵀ can be any linear combinations of that basis. The grouped witness gives a nonzero E_lower maximal minor in these coefficients at one Z in this rank-open. Some determinant coefficient in freely varied column-combination parameters is therefore nonzero as rational function of Z, proving that for generic Z this full-rank physical witness exists. This is exactly the dominance assertion, not independent placement of artificial quotient rows.

At the SAME grouped witness, E for polynomial degree≤d+1 has full row rank r (each group size≤d+2), B full row rank c and every column nonzero. All these are nonempty open properties in the common actual B family; they intersect the preimage of a generic Z-open (or use simultaneous determinant rank opens in the E(Z) parameter chart). Thus both actual interpolation ranks and nonzero primal columns can remain true while prescribing generic Z.

This lemma may be useful where w=c-K is small but K too large for free independent low-polynomial coefficient maps. It gives actual generic high quotient, NOT independent freedom of both this quotient and the E_i maps on the degree d+1 kernel. Those still arise from the same B, and simultaneous mixed transfer remains to be proved.
