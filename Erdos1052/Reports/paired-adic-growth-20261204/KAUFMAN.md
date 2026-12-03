# Fixed-power growth from the homogeneous p-adic logarithm estimate

There are fixed constants c > 0 and 0 < δ ≤ 1 such that every odd-e H2 solution satisfies

$$ M_2 \ge c\,s^{1+\delta}. $$

This deduction uses the homogeneous p-adic logarithm estimate attributed to R. M. Kaufman in V. G. Sprindžuk's published survey, Chapter IV, §3, pp. 34–35, equation (66) and its sharpening. The constants are uniform in s, e and M₅. This note does not compute a numerical exponent or a numerical c.

## The logarithm estimate and its hypotheses

Fix a prime p and multiplicatively independent algebraic numbers u₁,u₂ in the p-adic closure, with |uᵢ−1|ₚ < 1. For algebraic coefficients b₁,b₂ of bounded degree, not both zero, the result used is

$$ |b_1\log_p u_1+b_2\log_p u_2|_p > p^{-A\log H}, $$

where H ≥ 2 bounds their ordinary multiplicative heights. The constant and a fixed minimum for H, if needed, can depend on the fixed bases, prime and degree. All coefficients below lie in one fixed quadratic field. Their naive minimal-polynomial heights are also bounded directly. A formulation on any smaller fixed principal-unit neighborhood gives this same consequence: replace both bases by their fixed 5^T-th powers, with T large enough, and divide the resulting logarithmic form by 5^T.

Sprindžuk specifies the homogeneous form, multiplicative independence and coefficient-degree hypotheses immediately before (66) and gives the sharper height dependence on the next page. Van der Poorten independently identifies Kaufman's optimal dependence on the coefficient height for algebraic coefficients. The original paper is R. M. Kaufman, *Vestnik Moskov. Univ. Ser. I Mat. Mekh.* **26** (1971), no. 2, 3–10, English translation *Moscow University Mathematics Bulletin* **26** (1971), 57–63, MR 44#1631 (electronic MR0284404), Zbl 0241.10021. Its full text was not available during this verification. The homogeneous input used here was checked in the published survey. A later inhomogeneous restatement in Murty–Saradha, Lemma 12, assumes a nonzero constant coefficient and is not used.

- [Sprindžuk, *Achievements and problems in Diophantine approximation theory*, pp. 34–35, equation (66) and Kaufman's strengthening](https://www.mathnet.ru/links/7f9a032d762444290748696aa305f5b2/rm3565_eng.pdf#page=34)
- [Van der Poorten, *Computing the lower bound for linear forms in logarithms*, §1 and reference 16](https://www.numdam.org/item/SDPP_1975-1976__17_1_A16_0.pdf)
- [MathSciNet bibliographic record for Kaufman](https://mathscinet.ams.org/mathscinet-getitem?mr=284404)

## The two fixed logarithms

The [finite certificate](CERTIFICATES.md) gives packet inputs and references. The [mixed-sign report](../mixed-sign-pairs-20261204/README.md) proves M₂ > s² except possibly when s = q is prime in one of the classes 67,3649 modulo 5000. Work in one such class, let r = q modulo 8 in {1,3}, χ = χ(r), and Y = 2^((r+1)/2).

For x in the 5-adic integers put

$$ y(x)=Y\exp_5\!\left((x-r)\log_5(16)/8\right). $$

For an ordinary integer f ≡ r modulo 8, this equals 2^((f+1)/2). Since v₅(log₅ 16) = 1, it is a bijection onto Y(1+5ℤ₅). The polynomial F(y) = y²+2χy+12 has a unique root θ congruent to Y modulo 5: F(Y) is divisible by 5, and 2(Y+χ) is a unit. Thus y(α) = θ has a unique solution α in ℤ₅. Set

$$ \theta=-\chi\pm\sqrt{-11},\qquad
\alpha=r+\frac{8\log_5(\theta/Y)}{\log_5(16)},\qquad
N_\infty=-5-2\chi\theta. $$

In K = ℚ(√−11) the norm of θ is 12. Both bases 16 and θ/Y lie in 1+5ℤ₅ and are multiplicatively independent. Indeed a relation 16^i(θ/Y)^j = 1 gives 256^i(12/Y²)^j = 1 on taking the norm. Its 3-adic valuation gives j = 0, followed by i = 0. This also proves rational linear independence of their logarithms since log₅ is injective on principal units.

## Bounding the least remaining weight

Choose the guaranteed root p* = 1+12qk of N(q) of five-weight 0 with child product J* = 1+6qk. There is a different internal root, of child product at least 7, in D(q). Set t = M₂/q, and let m be the least five-weight over binary roots other than p*. Thus t > 42k > 1. A root attaining m has 5^m J ≥ 1+6q, giving

$$ 36qk < t\,5^m. \tag{1} $$

For m = 0 this already implies M₂ > 36q². Suppose m > 0. All other roots are −1 modulo 5^m, so D(q) = S(q)/5 ≡ −1 modulo 5^m, the sign being fixed modulo 5. Thus F(y(q)) = 2(S(q)+5) is divisible by 5^(m+1). In the difference F(y(q))−F(θ), the factor y(q)+θ+2χ is a unit, so v₅(y(q)−θ) ≥ m+1. The logarithm on principal units gives v₅(q−α) ≥ m. Moreover N(q) = S(q)−2χy(q) ≡ N∞ modulo 5^(m+1). The parity of the other roots of N(q) determines σ = ±1 such that 1+12qk ≡ σN(q) modulo 5^m. Hence

$$ \begin{aligned}
 \Lambda_k &=(1+12rk-\sigma N_\infty)\log_5 16
                     +96k\log_5(\theta/Y)\\
    &=(1+12k\alpha-\sigma N_\infty)\log_5 16,\qquad
 v_5(\Lambda_k)\ge m+1.
\end{aligned} $$

Both coefficients are algebraic integers in K and the second is nonzero. The two archimedean conjugates of the first have absolute value O(k+1); its monic quadratic equation has coefficients O((k+1)²). The second coefficient has height 96k. With both bases fixed, the homogeneous logarithm estimate gives m ≤ A log(2k). Taking the maximum over two branches and two signs makes this constant independent of q and k.

Choose fixed A′, B > 0 with 5^m ≤ A′ k^B, increasing B to at least 1. Combining (1) with k < t/42 gives

$$ 36q < A't\,k^{B-1} \le A't^B. $$

Therefore M₂ = qt ≥ c q^(1+1/B). Decreasing c if needed covers m = 0 and the previous quadratic bounds for composite and nonexceptional prime s. This proves the fixed-power estimate including both exceptional prime classes. Further progress toward finite solutions requires an incompatible upper bound or another obstruction in the high-growth regime.

## Dyadic sparsity of subquadratic exceptional prime exponents

Fix C > 0 and 0 < η < 1. Consider exceptional primes q in [Q,2Q) with M₂ ≤ C q^(2−η), for Q sufficiently large in terms of C,η. Fix one pair (r,σ) as above. Every root other than p* has 5^w > 36 q^η k/C, by the same two-root product estimate as (1). Set

$$ h(k)=1+\left\lfloor\log_5(36Q^\eta k/C)\right\rfloor. $$

The strict inequality gives w ≥ h(k) even when the logarithm is an integer. Take Q large enough that h(k) ≥ 1. The pair of digit constraints now gives q ≡ α modulo 5^h and 1+12kα ≡ σN∞ modulo 5^h with h = h(k). The 5-adic number α is a unit, as the first lift in [the finite certificate](CERTIFICATES.md) shows. Therefore every eligible k belongs to the corresponding residue class of the *same* 5-adic number (σN∞−1)/(12α), to precision h(k).

For two possible positive multipliers k₁ < k₂ on this branch, h(k₁) ≤ h(k₂), so their difference is divisible by 5^h(k₁). In particular k₂ > (1+36 Q^η/C) k₁. Since k ≤ C(2Q)^(1−η)/42, the number of possible multipliers on this branch is at most

$$ 1+\frac{\log\max(1,C(2Q)^{1-\eta}/42)}
                 {\log(1+36Q^\eta/C)}=O_{C,\eta}(1). $$

This spacing needs only integer congruences. For an improvement in the exponent count use also 5^m ≤ A′k^B established above, with B enlarged to exceed 1. One may equivalently use the [independent logarithmic bound](GAUDRON.md). Since m ≥ h(k), we get

$$ k \ge \left(36Q^\eta/(CA')\right)^{1/(B-1)}. $$

For each surviving k and branch, q lies in one class modulo 8·5^h(k). The number of integers from [Q,2Q) in that class is at most 1 + Q/(8·5^h(k)). Combining the last two estimates and summing over the bounded number of multipliers and four branches gives

$$ \#\{q\in[Q,2Q): M_2\le Cq^{2-\eta}\text{ for some odd-}e\text{ H2 solution with }s=q\}
 \ \ll_{C,\eta}\ 1+Q^{1-\eta-\eta/(B-1)}. $$

Here B is a fixed finite number independent of C, η and Q. It can be shared across the four branches. For sufficiently large Q the other prime branches are already excluded in this subquadratic range by M₂ > q². Counting compatible integer residue classes bounds the number of actual prime exponents, even if more than one solution or witness gives the same q.
