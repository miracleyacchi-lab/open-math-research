# Independent review of the prescribed-core prime-parent construction

Date: 2026-12-07 JST. Reviewer: `/root`.

Reviewed manuscript: `continuation_source_obstruction.md`, by `/root/source_obstruction`. This is an independent algebraic and analytic-input audit, not a formal Lean proof, a priority claim, or a full audit of the research archive. The accompanying finite certificate generator and separate verifier were read; the standard-library verifier was executed successfully.

## Verdict and scope

The proposition in Section 3 is correct under its stated hypotheses. It extends the already archived Chebotarev/squarefree-shift construction by prescribing the roots of an arbitrary fixed finite, complete, 3-free ordinary prime forest. It supplies infinitely many alternative prime parents with the stated exact row and binary-order conditions. It supplies neither a complete binary source nor a five source, and consequently does not disprove H2 or an overlap property for actual solutions.

The fixed forest C is 3-free. The entire D2 at the constructed odd exponent a cannot be 3-free, because 3 divides 2^a+1. There is no inconsistency: C and the new local tree are only parts of a possible source forest. Conversely, in an actual solution with odd e, D5 receives 3 directly and D2 is 3-free; then a must be even. The manuscript does not conflate these two situations.

## 1. Definitions and immediate supply

All ordinary labels are genuine primes outside 2 and 5. Completeness requires every ordinary factor of q+1 to be present and simple. The no-multiple-supplier condition makes the components rooted trees, because every child is strictly smaller than its parent. The forest may have several roots.

The definition of R as the product of the roots, rather than all labels, is essential and correct. Attaching all labels would duplicate every nonroot's incoming supply. Since 3 is excluded and the forest is complete, every label is 1 modulo 3. In particular, no root is 3 or 5 and all root congruences use pairwise coprime prime powers.

The CRT conditions impose a reduced residue class modulo

    M = 8 * 9 * 5^(w+1) * product_(q root) q^2
        * product_(7<=q<=B, q prime, q not root) q * t.

At a root q, p=q-1 modulo q^2 gives v_q(p+1)=1 and q does not divide p-1. At all other ordinary primes at most B, p=2 modulo q prevents both shifts from being divisible by q. The conditions at 2,3,5 give v_2(p+1)=2, v_2(p-1)=1, v_3(p-1)=1, v_3(p+1)=0, and v_5(p+1)=w. At t, p=2 modulo t prevents t from dividing either shift. Thus all prime divisors of the CRT modulus are handled before the squarefree tail argument.

Each reduced congruence class exists by CRT. Its residue is 1 modulo 3, which is exactly the compatibility needed for the next step.

## 2. Splitting field and density coefficient

The splitting field K of x^3-2 has group S3: irreducibility follows by Eisenstein, and the discriminant -108 is not a rational square. Its largest abelian Galois subextension is its quadratic subfield Q(zeta_3).

For a multiple m of M, K intersect Q(zeta_m) is Galois and abelian over Q, hence contained in Q(zeta_3). Since 3 divides m, equality holds. Therefore the compositum has degree 3*phi(m). The compatible pair consisting of the identity on K and the prescribed cyclotomic automorphism is central in the compositum group, so its conjugacy class has one element. The unconditional Chebotarev density is exactly 1/(3*phi(m)).

For an independent reference check, I read J. S. Milne, *Algebraic Number Theory*, version 3.08, Theorem 8.31 and its natural-density definition 8.30 (printed p. 147; PDF page index 148). For the base field Q, this density together with the prime number theorem gives the Li(x)/(3*phi(m)) asymptotic used in the manuscript. No GRH is needed. The manuscript's author independently checked the unconditional Chebotarev statement in Appendix A of Lee's published article. I did not obtain the published appendix in the direct root fetch and do not count it as my own full read.

- [Milne author notes](https://www.jmilne.org/math/CourseNotes/ANT.pdf).
- [Lee published article](https://academic.oup.com/qjmath/article/74/4/1505/7240642?searchresult=1), DOI 10.1093/qmath/haad031.

Complete splitting gives a cube root of 2 modulo each unramified prime in the specified class. The finite ramified exceptions do not affect the density or infinitude assertion.

## 3. Simultaneous squarefreeness: the infinite tail is controlled

For any fixed additional cutoff Q, the two forbidden classes modulo q^2 are distinct reduced classes for every q not dividing M. Adjoining these square moduli still contains 3 in the total modulus, so the same compositum calculation applies to every allowed class. The exact finite-sieve coefficient is therefore

    delta_Q = 1/(3*phi(M)) * product_(q<=Q, q not dividing M)
              (1-2/(q(q-1))).

All such q are at least 7. The elementary product inequality and the telescoping sum give a lower bound 2/3 for the infinite product. This proves its positivity, but does not by itself justify exchanging an infinite sieve with a limit. The manuscript supplies the missing uniform tail estimate.

For Q<q<=x^(1/4), Brun-Titchmarsh gives at most 4*x/(q(q-1)*log x) for either sign. Summing both signs gives at most 8*x/(Q*log x). The bound holds without retaining the CRT or splitting restrictions, so it is a valid upper bound for the subset being removed.

For x^(1/4)<q<=sqrt(x+1), counting all integers in the two classes gives O(x^(3/4)+sqrt(x)); summation over integers rather than primes suffices. This is o(Li(x)). Larger q cannot divide either shift to the second power. The exact restrictions at primes dividing M have already been enforced.

Consequently, for fixed Q, the limsup of the discarded tail divided by Li(x) is at most 8/Q. Letting Q tend to infinity sandwiches the surviving set's asymptotic coefficient between the common limit of delta_Q. The density is positive, at least 2/(9*phi(M)). No independence assumption for infinitely many congruences is being smuggled into the proof.

I checked the Brun-Titchmarsh input in H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Theorem 2, equation (1.10), printed p. 121. Its short-interval statement implies the displayed initial-interval version by taking the starting point to zero. The denominators are positive in the chosen range q^2<=sqrt(x).

- [Author-hosted original paper](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf).
- [DOI](https://doi.org/10.1112/S0025579300004708).

## 4. Order, correction of a, and unboundedness

The supplementary quadratic reciprocity formula at p=3 modulo 8 gives (2/p)=-1. Since v_2(p-1)=1, the order has exactly one factor 2. Since 2 is a cube and v_3(p-1)=1, its order has no factor 3. Squarefreeness of (p-1)/2 implies ord_p(2)=2d with d odd and squarefree. The CRT removed all possible factors at most B other than 3, and the cube condition removes 3. The condition at t gives t not dividing d.

The correction a=d or td is necessary and valid. The absence of a factor 3 in d alone would not force d=1 modulo 6. Multiplication by t=2 modulo 3 in exactly the other case gives a=1 modulo 6, preserves oddness and squarefreeness, and keeps all prime factors above B. Since B>=7, the mod-10 and mod-14 filters hold; oddness handles every listed dyadic valuation filter. These are all the literal a restrictions, without making any claim about an e value.

The order 2d gives 2^d=-1 modulo p; a/d is odd, so p divides 2^a+1. Since p does not divide 2d, p also divides Phi_(2d)(2). If d were bounded on the infinite prime set, all its members would divide a fixed finite product of 2^j+1, impossible. Thus p,d,a are unbounded.

## 5. Full-source completion and the square-scale caveat

The proposition deliberately does not control the complete descendants of J, source multiplicities v_p(2^a+1), the other binary-source factors, total five-charge, or the five-source 5^e+1. Alternative parents cannot coexist above the same roots in one unique-supply forest. These are not removable bookkeeping details: they are the conditions that prevent the proposition from being a counterexample to actual H2 or the quantitative overlap hypothesis.

The extra square-scale limitation is also correct. If p divides 2^a+1 and p>2^(a/2), then ord_p(2)<=2a<4 log_2 p. Every prime up to x with such small order divides the product of 2^m-1 for m<=4 log_2 x. Its binary logarithm is O((log x)^2), so the number of distinct prime factors is at most of that order. Relative to the positive-density prime set just constructed, this is a zero-density exception. The construction does not establish infinitude in this exceptional set and does not claim every root in an H2 solution lies there.

## 6. Finite certificate replay

The generator uses SymPy for proposals, but its retained primes have complete recursive Lucas certificates. The separate verifier uses only the standard library. The complete factorization of n-1 and the modular-power tests establish that a certified base has order exactly n-1. The existence of such a unit modulo n forces phi(n)>=n-1, and hence n is prime (with 2 as the base case).

I read the generator and verifier, and independently ran the verifier against the saved JSON. It returned PASS for all 25 controls and 215 certified primes. It also checked exact rows, orders, all literal a filters, and the full one-root closures. Exactly one of the 25 closures was collision-free and 3-free; the saved output does not conceal the other 24 failures of full local completion.

For the successful 10-vertex example, the h values sum to 27 and the w values to 3. Its root 12187121179 divides the binary source at a=34530176671. The local tree still is not the complete factorization closure of that source, and has no accompanying five-source or e. Its status is a finite local arithmetic control, not an H2 witness.

No new Lean run or kernel certification was performed. The infinitude assertion rests on the complete paper proof and the stated external theorems; the finite certificates verify only the recorded examples.
