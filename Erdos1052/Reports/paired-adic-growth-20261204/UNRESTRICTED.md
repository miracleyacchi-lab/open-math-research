# A consequence for arbitrary unitary perfect numbers

## A large primary factor forces a large part outside any fixed prime set in the next divisor sum

Fix a prime b, a finite set S of rational primes containing b, and ε>0. Write [m]outside for the product, with multiplicity, of the prime powers in m whose base is outside S. There exist δ>0 and n₀, depending only on b, S, ε, with the following property. Suppose n≥n₀, p is an odd prime, pᵘ divides bⁿ+1, t≥u≥1 and u log p≥εn. Then

    log [pᵗ+1]outside ≥ δ n.                                      (1)

Both exponents u and t may vary. The statement includes arbitrarily large valuations at p. No constraint on the other prime factors of bⁿ+1 is needed. The argument gives existence of the constants. The exponential size here is the total with multiplicities outside S.

### Proof

If (1) failed, there would be a sequence n→∞ with the stated hypotheses and outside height o(n). First consider t→∞. For an odd ℓ in S other than p, whenever ℓ divides pᵗ+1, ord_ℓ(p) divides 2t and ℓ−1. Applying the odd-prime lifting-the-exponent identity to p raised to this order gives

    v_ℓ(pᵗ+1) ≤ v_ℓ(p^{ℓ−1}−1) + v_ℓ(2t).

For ℓ=p the contribution is zero. At ℓ=2 the valuation is 1 for even t and v₂(p+1) for odd t. Consequently the logarithm of the S-part of pᵗ+1 is at most C_S log(p+1)+|S|log(2t). Uniformly for p≥3 this is o(t log p) when t→∞. The outside logarithm is then (1+o(1))t log p ≥ (1+o(1))εn, a contradiction. It remains to consider a subsequence with t bounded, and hence log p ≥ c n for some c>0.

Use the two-variable almost-S-unit gcd theorem of Xiao over the rationals, adjoining the infinite place to S. Set x=b^{2n}, y=pᵗ+1. Their maximum logarithmic height is O(n), since p≤bⁿ+1 and t is bounded. Their joint height is at least 2n log b and their height outside S equals log[y]outside=o(n). They fall in the required almost-unit set for every fixed positive thickness eventually. The coprime polynomials X−1 and Y−1 both take value −1 at the origin. Now p divides gcd(x−1,y−1), so its logarithm is at least cn. Choosing the epsilon of Xiao's theorem small enough forces the sequence into a proper closed exceptional subset of the two-dimensional torus. The theorem allows it to be chosen as a union of positive-dimensional torus cosets. Here there are finitely many: any such one-dimensional closed irreducible coset is an irreducible component of the proper closed subset. Isolated exceptions would also be harmless. Pass to one fixed coset with equation xⁱyʲ=d, (i,j)≠(0,0). Its value d is rational and positive since the points are rational and positive.

Both x and y are 1 modulo p. Along this subsequence p→∞, so reduction modulo p, clearing denominators, forces d=1. Since x,y>1 the exponents i,j are nonzero and dependence with a pure b power implies y=bʰ for a positive integer h. The order of b modulo the odd prime p is even, since bⁿ is −1 modulo p; also this order divides h since bʰ=pᵗ+1. Write bʰ−1=(b^{h/2}−1)(b^{h/2}+1)=pᵗ. The two factors differ by 2 and cannot both be divisible by the odd prime p, hence the smaller one is 1. This forces b=2, h=2, p=3, contrary to p→∞. This proves (1).

Reference: Zheng Xiao, Theorem 1.3 and its torus-coset clause, [arXiv version](https://arxiv.org/pdf/2110.01751), [published version](https://doi.org/10.1007/s00209-024-03453-4).

## Application to the full problem

Let N be any unitary perfect number, a=v₂(N). For every fixed r≥1 and every fixed finite S containing 2, there are δ>0 and a₀ such that if a≥a₀ and the number of distinct prime factors of 2ᵃ+1 is at most r, there is a prime p dividing 2ᵃ+1 for which

    log [p^{v_p(N)}+1]outside ≥ δ a.                              (2)

Indeed at least one full prime power pᵘ in 2ᵃ+1 has u log p ≥ log(2ᵃ+1)/r. This p is odd. As 2ᵃ+1 is one factor of σ*(N)=2N, u≤v_p(N). Apply (1) with b=2 and ε=(log 2)/r. In turn p^{v_p(N)}+1 also divides 2N. Thus (2) constrains a specific second factor in the divisor-sum equation, including when N has several repeated odd primes. The inequality allows many primes outside S and large multiplicities. It gives no upper bound on a or N.
