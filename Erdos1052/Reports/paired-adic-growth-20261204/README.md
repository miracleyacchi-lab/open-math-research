# Two signed factors at the same 5-adic place

Research checkpoint, 2026-12-04 JST. Baseline main 12fb4247ac38e75b06ebfe6deda9a7b0ed5ae553; shared-ledger blob 1743b730255397487723ee9c04f896c53fb89f3c. The [exact H2](../../Research/legacy/phase9/target_H2.txt) and the original finiteness problem remain open.

## A uniform restriction on odd-e H2

Write a=2s and let M₂ be the product of all ordinary immediate children of true binary-source roots, in the notation of the [preceding report](../mixed-sign-pairs-20261204/README.md). For every fixed C>0, the set of admissible s with M₂≤Cs is bounded. The assertion quantifies over all odd-e solutions of this H2 and places no bound on e, M₅, depth, or number of roots.

The preceding report gives M₂>s² for composite s and for all primes outside two classes. For the two remaining classes s=q prime, factor Φ₄q(2)=N_q D_q. With y=χ(q)2^((q−1)/2), the two integer factors are N_q=1+2y²−2y, D_q=(1+2y²+2y)/5. In N_q there is a root p₀=1+12kq with J₀=(p₀+1)/2=1+6kq. Every other root p has p+1=2·5ʷJ and 5ʷJ≥6q+1. D_q has an internal root with J≥7, and D_q≡−1 mod 5. These are inherited first-layer facts.

Suppose M₂≤Cq with q unbounded. Extract constant k, a fixed q mod 8, a 5-adic limit ξ of q and a fixed parity for the number of remaining N_q roots. Their individual J's are bounded by C/6, so every w apart from the distinguished root tends uniformly to infinity. At any fixed precision the products of the remaining roots are just their parity signs; this holds for unbounded root counts too. Thus D_q→−1 and N_q→ε(1+12kξ). Passing to a subsequence, y tends to a 5-adic unit z satisfying z²+z+3=0 and −5−4z=ε(1+12kξ). Consequently ξ is algebraic. Write log₅ for the 5-adic logarithm killing roots of unity; 2log₅ z=(ξ−1)log₅ 2. But z and 2 have independent logarithms over the rationals: take fourth powers, use injectivity on 1+5Z₅ and norms from ℚ(√−11), with Norm(z)=3 and Norm(2)=4. Baker–Brumer gives independence over the algebraic numbers, a contradiction. This excludes an entire asymptotic regime beyond the previously proved candidate-count estimate. It does not bound M₂ from above.

[Brumer (1967)](https://doi.org/10.1112/S0025579300003703). Mathematical argument, independently checked on paper; no kernel certification of this result.
