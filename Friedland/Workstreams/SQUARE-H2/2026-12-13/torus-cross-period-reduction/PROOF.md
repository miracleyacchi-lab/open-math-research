# Torus cross: two cyclic periods replace 15,750 ordered pairs by 35 checks

## Status and exact scope
Mathematical reduction of the retained (13,258,258) anchor's CROSS requirement. All 35 necessary representative ranks were independently computed by exact modular Gaussian elimination from the original 377 coefficients. Not yet Lean-verified; no new full H2 theorem or official acceptance. Local and stacked checks are separate and unchanged. Do not start the old full PC sweep.

Original source: commit 80f0c8717a7c5ee8b11bb870d5b8b12c52d89214, TorusAnchor13_258Input.lean blob c224ec398ed63472daa52043a634dd6854a70cf3, TorusAnchor13_258DirectCross.lean blob 4182dda7475e32f24ef85c42e0ed566ac87462d8. The direct lookup equality has strict remote evidence in run 49068073623. No coefficient change.

## General lemma
Let F be a field, g in F^*, and X, Y, Z be matrices indexed by t,i in {0,...,a-1} and u,v in {0,1}. For block exponents b,c in the integers, define the 4a by 4a matrix M(b,c), with rows (t,arm,j), columns (i,u,v):
* arm 0: [j=v] X(t,i) Y(t,u) g^(b i).
* arm 1: [j=u] X(t,i) Z(t,v) g^(c i).
Let D_b be the invertible diagonal matrix with entry g^(b i) at column (i,u,v). Then M(b,c)=M(0,c-b) D_b entrywise. In particular, rank M(b,c)=rank M(0,c-b). If g has finite order L, this rank depends only on (c-b) mod L. This is valid for all b,c, including negative differences; it is not an empirical rank pattern. Row/column ordering may be arbitrary if the same ordering is retained.

## Application to the exact retained coefficients
For p=1009 or 1013, the reduction modulo p of pureValue(b,t,i) is base(t,i)*11^(36*b*i), for i<13. At columns 13+u and 21+v (u,v<2) the exponent is zero, so these entries are unchanged modulo p. Reduction modulo 1022117 does not change either residue since 1022117=1009*1013. The repeated-squaring implementation modPowAux equals ordinary exponentiation modulo this product on the required range: at each step, acc*v^n modulo the modulus is invariant; n is halved, and 32 iterations suffice since n<=125*36*12=54000<2^32. Thus the exact directCross definition, modulo p, satisfies the general lemma with g=11^36 mod p, not a surrogate matrix. Any nonzero determinant modulo p implies the original integer determinant is nonzero, hence the complex cross map is injective.

For p=1009, g=670 has order 28. All residues 1,...,27 give rank 52. For p=1013, g=645 has order 23. For distinct b,c in 0,...,125 the signed difference d is nonzero with |d|<=125. If 28 does not divide d, use p=1009. Otherwise d is one of ±28, ±56, ±84, ±112; its residues modulo 23 are {3,5,8,10,13,15,18,20}. All eight representative matrices have rank 52 modulo 1013. There is no simultaneous divisibility: lcm(28,23)=644. The finite arithmetic for the 27+8 checks is reproducible with verify.py. The independent exact calculation also checked all nonzero residues modulo 23 (22 successes); only eight are required. At residue zero both fields have rank 39; no zero-residue check is incorrectly assumed invertible.

Therefore all 126*125=15750 ordered cross pairs have complex rank 52. Only 35 representative eliminations are needed, a 450x reduction of this obligation. No conclusion is drawn about other H2 branches or total Lean RAM.

## Lean integration obligation
Prove the coefficient and diagonal identity over ZMod 1009/1013, certify the orders and representative determinants using allowed kernel-checked computation, lift nonzero determinants from the residue fields to complex matrices, then connect the cross injectivity hypothesis directly to the retained HeadCoreSupport/HeadCoreFactorPort endpoint. Avoid trying to transfer a Boolean checker value by rank invariance unless completeness of that checker has been proved. Reuse a mathematical injectivity lemma instead. Keep original modules as backup; do not add a new full sweep.
