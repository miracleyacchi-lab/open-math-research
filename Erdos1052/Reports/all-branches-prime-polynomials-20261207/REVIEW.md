# Independent review: the root disk on all exact-E branches

2026-12-07 JST. Reviewer: `/root/prime_rigidity`.

Reviewed manuscript: `/workspace/scratch/82fca10a0566/continuation_all_branches_root_disk.md`.

Reviewed SHA-256: `5ede9cf95ca6d78bc9833d448676b7de3e6bedae6a7ca13298cc5165bde46384`.

## Verdict

**Pass.** The exceptional-vertex induction is complete and proves the asserted strict disk for every actual complete ordinary-prime forest with unique supply, with ordinary primes defined to exclude 2 and 5. It removes the earlier odd-e restriction. The consequences for the highest-U coefficient, prime-value irreducibility, and pairwise coprimality also follow as stated.

The full new manuscript was read and every displayed inequality and case distinction was checked. The all-branches extension was proposed by `/root`, written and separately checked by `/root/global_arithmetic`, and independently reviewed here. The earlier fixed-evaluation irreducibility proof was already reviewed in `continuation_root_disk_review.md`; its proof is repeated correctly in the new manuscript. No optimal-radius analysis or new research extension is included in this review.

The meaning of all branches is important: the theorem covers both exponent parities and both source forests within the exact 2-and-5 balance (E), as well as any genuine forest with the same complete-row and unique-supply properties. It is not a proof of H2 or of the finiteness of all unitary-perfect numbers.

## 1. Actual forest hypotheses

The precise hypotheses are a finite set of distinct prime labels outside {2,5}, the complete factorizations

    p+1=2^h_p 5^w_p product_(q child of p) q,
    h_p>=1, w_p>=0,

ordinary multiplicity one in each row, and at most one supplying parent row for each ordinary prime globally. Children are smaller than their parent. These conditions give genuine trees rather than a formal recursive expression with repeated labels.

The ordinary-prime valuations of exact balance (E) imply all these properties. They also imply that forest roots receive their single supply from the two sources. The theorem itself needs no further source information, parity restriction, or charge bound.

In particular, the variable Z continues to encode the power of 2 even for the forest attached to the five-source. Every row has h_p>=1 because p is odd. There is no illicit exchange of the roles of 2 and 5 when applying the result to D5.

The two structural consequences used later are correct:

- Every prime in a subtree without 3 is congruent to 1 modulo 3. A prime congruent to 2 would have a row divisible by 3, contradicting completeness and absence of 3 in that subtree.
- At most one child subtree of a vertex contains 3. Otherwise the same ordinary prime would be supplied more than once. Since the actual subtree at 11 contains the row 11+1=4*3, children 3 and 11 cannot occur together.

The exclusion of 5 as an ordinary vertex is also used explicitly in the exceptional parent classification. It is part of the original setup, not an added bound.

## 2. Constants and exact algebra

The defining equation is

    rho^2(rho-1)=1.

The function on the left increases strictly for rho>1. At sqrt(2) it is 2sqrt(2)-2<1, and at 3/2 it is 9/8>1. Hence

    sqrt(2)<rho<3/2.

With K=rho^2 and A=K-1, this gives K>2 and A>1. From rho^3=rho^2+1 one obtains

    rho K-1=K,
    rho^4=K+rho+1,
    K A-1=rho,
    rho^3 A-1=K+rho-1>K.

These identities justify all transitions in the proof. Unlike the earlier radius-dependent invariant 1/(r-1), K is fixed here. The induction is therefore valid over the entire region r=|z|>=rho without a separate restriction r<=2.

## 3. The two exceptional vertices

The complete actual row at 3 forces F_3(Z)=Z^2-1. Thus

    |F_3(z)|>=r^2-1>=A>0.

The complete actual row at 11 forces

    F_11(Z)=Z^2 F_3(Z)-1=Z^4-Z^2-1.

The reverse triangle inequality and the preceding bound give

    |F_11(z)|>=r^2 |F_3(z)|-1>=K A-1=rho>0.

No strong K bound is wrongly assigned to either exception. Both remain nonzero on the closed exterior of the disk, including its boundary.

For a different pure leaf, primality excludes h=1 and the label 3 accounts for h=2. Thus h>=3, giving |F_p(z)|>=rho^3-1=K. A charged leaf gives |F_p(z)|>=5rho-1>K. The latter inequality follows from rho>1 and K<9/4. These cases exhaust the leaves.

## 4. Exhaustiveness of the internal-vertex induction

Assume the asserted bounds hold for all children of a nonexceptional internal vertex.

### A child equal to 3

Every other child is different from 3 and 11, so its inductive bound is K. For d children the bound is

    |F_p(z)|>=5^w rho^h A K^(d-1)-1.

If w=0 and d=1, the exact prime label is 3*2^h-1. The value h=1 is 5, which is not an ordinary vertex, and h=2 is the already treated exception 11. Hence h>=3, giving rho^3 A-1=K+rho-1>K.

If w=0 and d>=2, the additional child contributes at least K. Since rho K=rho^3, the same lower bound follows. If w>=1, all additional factors are at least one, and the lower bound is at least 5rho A-1>5rho-1>K because A>1.

The three possibilities are exhaustive. Neither a small exponent nor a large branching degree is omitted.

### A child equal to 11

The row at 11 already supplies the prime 3. Unique supply therefore forbids 3 from also dividing the parent's row. The parent is a prime larger than 11, so it must be 1 modulo 3. Every other child subtree is 3-free and its root is 1 modulo 3. Reduction of the complete parent row gives

    2 == 2(-1)^(h+w) mod 3,

and therefore h+w is even.

This is the essential arithmetic step. If w=0, it forces h>=2, so the weak child bound rho is restored to the strong parent bound:

    |F_p(z)|>=rho^2 rho K^(d-1)-1>=rho^3-1=K.

If w>=1, the estimate 5rho^2-1=5K-1>K suffices. All other children have strong bounds; no assumption about their depth is needed.

### No exceptional child

If no child equals 3 or 11, all child values have modulus at least K by induction, even if one contains 3 deeper in its subtree. Thus

    |F_p(z)|>=rho K^d-1>=rho K-1=K.

The cases cannot overlap at simultaneous children 3 and 11, because unique supply excludes that configuration. They cover every possible vertex, proving the induction. Every lower bound is positive at r=rho, so the resulting root inequality is strictly |alpha|<rho.

## 5. Why this is a theorem about genuine forests

The new argument should not be transferred to arbitrary formal recursive trees after dropping the actual-prime and excluded-5 hypotheses. A simple exact check illustrates this boundary. A formal chain with leaf polynomial Z^2-1 followed by two unary h=1 steps has evaluation labels 3,5,9 and top polynomial

    Z^4-Z^2-Z-1=(Z+1)(Z^3-Z^2-1).

It has rho itself as a root. This is not an admissible ordinary-prime forest: 5 is excluded as an ordinary vertex and 9 is composite. The final manuscript does not admit such chains. Its strict radius is obtained using the genuine arithmetic in the exceptional cases, rather than by assuming a stronger generic recursive inequality.

## 6. Highest coefficient and irreducibility

Each maximal pure component outside the charged ancestor set is itself a complete genuine subtree and inherits unique supply. Applying the all-branches theorem to its polynomial is valid even if it contains 3 or 11. The highest-U coefficient is the product of these factors and a monomial. Its possible zero roots are also inside the disk. The W=0 case follows directly, and an empty forest has polynomial 1.

For every actual vertex polynomial F_p, the constant term is -1 and F_p(2)=p is prime. Removing the full multiplicity k_p of Z-1 gives an integer primitive polynomial G_p with constant coefficient +1 or -1, G_p(1) nonzero and G_p(2)=p.

For any nonconstant integer factor H of G_p, all its roots satisfy Re(alpha)<3/2. The identity

    |2-alpha|^2-|1-alpha|^2=3-2 Re(alpha)>0

gives |H(2)|>|H(1)|>=1. A nontrivial rational factorization of G_p would give two nonconstant integer factors by Gauss's lemma. Both would have evaluations at 2 of absolute value at least two, contradicting the prime value. No monicity is needed; the leading coefficient cancels in the distance comparison.

If the vertex p itself has positive five-charge, F_p(1) is -1 modulo 5, so k_p=0 and F_p itself is irreducible. The manuscript correctly does not replace charge at p by positive total charge somewhere in its descendants.

Distinct G_p are primitive irreducible polynomials with positive leading coefficients. If they had a common factor, they would be equal, and evaluating at 2 would equate the distinct prime labels. Thus pairwise coprimality holds for all vertices. It follows that any forest product becomes squarefree over Q after all Z-1 factors are removed. A product over several source roots is not asserted to be irreducible.

## 7. Scope of the conclusion

The former odd-e condition is genuinely removed by the 3/11 case analysis. Both D2 and D5, and both exponent parities, are covered within exact E. No e>=41 assumption is needed. The result also applies to genuine forests satisfying the stated complete-row and unique-supply conditions without first being supplied by an exact-E solution.

The theorem controls root locations and the form of the rational factorization. It does not control the degree, the multiplicity of Z-1, the number of components, the total charge, or either source exponent. Positive real roots between 1 and rho remain possible. The evaluated source equation is never promoted to a polynomial identity.

Therefore this is an unconditional structural result for every relevant exact-E branch, with a correctly stated remaining degree and size gap. It does not establish the required uniform bound in H2. No finite experiment, new external theorem, Lean execution, or formal acceptance was used as the proof. No correction to the final hashed manuscript is requested.
