# Independent review: fixed-point polynomial arithmetic

2026-12-07 JST. Reviewer: `/root/prime_rigidity`.

Reviewed manuscript: `next_polynomial_arithmetic.md`, SHA256 `4232383c6960376d015a90d1205c6d47398be005480ecd975c372629dd8489aa` (19060 bytes). The entire manuscript, Sections 1–8, was read. Existing manuscripts were not edited. This is a mathematical review of the stated hypotheses and proofs, not a Lean verification or a worldwide novelty audit.

## Verdict

**PASS.** The actual five-variable irreducibility, the two-variable irreducibility after removing the exact polynomial multiplicity kappa, the edge resultant identity, and the fixed-source norm estimates are valid under the stated genuine complete-row hypotheses and the inherited all-branches root-disk theorem. The artificial construction and its derivative audit are correctly limited to the summaries they preserve. The manuscript does not infer a bound for the original exponents or H2.

## 1. The specialization H_p(U)=P_p(2,U)

The induction on `|U|>=1` is valid because every row coefficient is `2^h>=2`, all child specializations have modulus at least one, and subtraction of one leaves modulus at least one. Positive total charge W gives positive degree exactly W: the leading coefficients specialize to positive numbers, so degree cannot drop. Hence every root of nonconstant H lies strictly inside the unit disk.

For each nonconstant integer factor A, the strict inequality `|A(5)|>4^(deg A)>1` follows from its roots and its nonzero integer leading coefficient. Prime evaluation excludes both two nonconstant integer factors and nonunit integer content. The manuscript explicitly excludes the constant W=0 case from primitivity and irreducibility, as required.

## 2. The bivariate core and the two multiplicities

The polynomial P has integer content one because its Z-constant coefficient is -1. If an integer factor has positive U degree, it cannot lose that degree on setting Z=2: otherwise the product of highest-U coefficients would vanish there, contradicting the established degree of H. Irreducibility of H therefore leaves one positive-U-degree irreducible factor, with multiplicity one.

The remaining Z-only factor A has A(2)=+1 or -1. After removing its full power of Z-1, the remaining B has B(1) a nonzero integer. For every root alpha of B, the inherited strict root disk gives `|2-alpha|>|1-alpha|`, since rho<3/2. Thus a nonconstant B would have `|B(2)|>|B(1)|>=1`, a contradiction. This proves the claimed bivariate irreducibility after removal of `(Z-1)^kappa`.

The distinction between kappa (a factor in Q[Z,U]) and k (the multiplicity after U=5) is correctly maintained. The genuine 20023 chain has P(1,U)=U-5 and derivative 36 after specialization, proving kappa=0<k=1. Its fixed-tree arithmetic was independently checked in `next_polynomial_signature_check.py`.

For both one-variable and bivariate cores, the stated constant coefficient normalization makes rational associates differ only by a sign. Their positive distinct prime evaluations therefore prove the stated pairwise coprimality.

## 3. Exact edge resultant identities

For a child q of p, every root of G_q is a root of F_q, hence F_p equals -1 there. The resultant formula therefore gives exactly `Res(G_q,F_p)=(-1)^(deg G_q)*5^(W_q D_p)`. Factoring the parent yields the displayed absolute formula with `|G_q(1)|^(k_p)`.

Over Q(U), the leading Z coefficient of R_q is U^(W_q), and the same evaluation at its roots gives the factor U^(W_q D_p). When kappa_p>0, the identity `U^(w_p)*product P_q(1,U)=1` forces w_p=0 and every child value to be an integer polynomial unit. In particular kappa_q=0 and R_q(1,U)=+1 or -1. Dividing off the parent's Z-1 factor therefore changes only the sign. This validates the exponent and scope of formula (5).

The degree D_p remains unrestricted. The manuscript does not replace this resultant identity by a degree bound.

## 4. Source norms

For a binary source prime p other than 3, no factor of G_p is cyclotomic. The charged case follows from primitive irreducibility and leading coefficient 5^(W_p)>1; the pure internal case follows from a real root greater than one; the pure leaf case reduces to the prime exponent of a Mersenne prime. The source exception p=3 and odd a is handled explicitly. This agrees with the complete classification in `next_polynomial_signature.md`.

A common root 2 after reduction modulo p makes the nonzero binary resultant divisible by p. Both upper estimates in (6) are independently valid. Neither is substituted for the other. In the five direction, roots of H lie strictly inside the unit circle, so the resultant against U^e+1 is nonzero; its reduction has common root 5. Its leading coefficient need not be a power of two, and the manuscript correctly includes all unchanged pure subtree values in that coefficient before bounding it by 2^(D_p).

## 5. Artificial construction and scope

The decomposition of S=C*2^D-p into its coefficient at 2^(D-1) and its smaller binary part gives c<=C-1 and an odd nonzero remainder. The displayed Q therefore has the required constant term, leading coefficient, degree and evaluation. The reverse triangle estimate is positive for every radius at least 7/5, uniformly for C>=5. The strict disk and prime evaluation give its core irreducibility. At Q(1)=0, the derivative expression is strictly positive, proving that only multiplicities zero and one occur in this artificial family.

The corrected control has F_109(1)=-6; the artificial Q_109(1)=0, so it demonstrates a failure to retain direct-charge row information. Replacing source root polynomials retains numerical degrees, charges and evaluations but does not retain the recursive edge identities. The manuscript expressly avoids claiming an unbounded family of complete source solutions. The individual unbounded construction using Fermat divisors has the claimed order and source divisibility and does not claim ordinary forest completion.

## 6. Derivative audit and final limitation

The exact derivative numerator and the geometric sum in Section 7 agree. Using c<=C-1 and p>C*2^(D-1) proves the single-root bound `epsilon_Q<1+2/C`. The subsequent estimate retains a logarithmic factor; splitting the geometric tail as written gives the stated safe constant three. The sparse binary pattern demonstrates failure of a uniform linear bound at the level of unrestricted odd evaluations, and the text does not assert that those evaluations are infinitely often prime.

The distinction between a uniform individual bound and a sum over an uncontrolled number of roots is maintained. The final unit-resultant cyclotomic example is correctly stated without prime-value or source hypotheses. No argument silently fixes the degree, the number of roots, a number field, or the original exponents.

The result is a verified strengthening of genuine polynomial structure, with explicit degree and charge costs still preventing the requested uniform source bound.
