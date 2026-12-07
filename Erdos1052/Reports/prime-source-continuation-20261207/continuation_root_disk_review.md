# Review: leaf-sensitive root disk and prime-value irreducibility

2026-12-07 JST. Reviewer: `/root/prime_rigidity`.

Reviewed manuscript: `/workspace/scratch/82fca10a0566/continuation_positive_check.md`.

Reviewed SHA-256: `c067c981dcee8bb8c844631f289333ceb6ba406a52a9a2f6368bc1acf928629d`.

The previous manuscript, `continuation_global_arithmetic.md`, remains unchanged at SHA-256 `050da01b3709a22e0adcf45091a0848780891305815c46565731d96cf64b3448`.

## Verdict and review provenance

**Pass for every stated theorem and corollary.** The root disk and the fixed-evaluation irreducibility conclusion are unconditional statements on the actual odd-e branch. Neither supplies a uniform bound on the source exponent or resolves H2.

The pure-tree radius argument was supplied by `/root/global_arithmetic` and independently checked here. The extension to charged-tree specializations was proposed by `/root` and checked by both investigators. During review, this reviewer proposed the comparison of the evaluations at 2 and 1 that yields irreducibility after removal of the factors Z-1; the author independently checked and incorporated it. Thus the present document verifies that corollary's proof and hypotheses, but should not be represented as an independent second discovery of it.

I read the complete current manuscript and then checked the final added charged-root and pairwise-coprimality paragraphs. I also compared Sections 1–2 of `Erdos1052/Reports/root-disk-residual-20261205/PROOF.md` and Section 3 of `Erdos1052/Reports/simultaneous-compression-20261204/PROOF.md`. Those earlier reports already combine root bounds with prime evaluations at a sufficiently large moving scale. The distinction established here is the smaller disk and the irreducibility conclusion at the actual fixed point 2, with the Z-1 factors expressly retained. Targeted searches did not identify the same leaf-sensitive radius statement. No literature-wide priority or exhaustive archive reproof is certified.

## 1. Branch allocation and the leaf hypothesis

In exact balance (E), ordinary primes occur with exponent one on the right-hand side. Their valuations on the left prove both complete ordinary factor closure and unique supply. For odd e, the prime 3 divides 5^e+1. It therefore belongs to the five-source, and no vertex or source factor in the binary forest can supply it again. Consequently the entire binary forest D2 is 3-free.

This argument concerns odd e. Substituting odd a would reverse the source allocation of 3 and would be incorrect. The final manuscript explicitly makes this distinction and does not extend the conclusion to even-e H2 without a separate hypothesis.

A pure leaf in D2 has actual prime label 2^h-1. The choices h=1 and h=2 give respectively the nonprime label 1 and the excluded prime 3. Therefore h>=3. Every maximal component outside the charged ancestor set is a complete subtree, so its leaves are actual pure leaves of D2; removing the ancestor set does not create an artificial leaf with an uncontrolled exponent. This validates the minimum-leaf hypothesis for the highest-U coefficient.

For the entire specialized tree, a leaf is either pure with h>=3, or charged with w>=1 and h>=1. These are exactly the two cases used in the proof. No bound on w, the number of leaves, or the depth is used.

## 2. Pure-tree disk, including its boundary

For m>=1, the function r^(m-1)(r-1) is continuous and strictly increasing on r>1, starts at zero and tends to infinity. Thus the defining equation gives exactly one rho_m>1. It gives rho_1=2, and rho_m<2 for m>=2.

Fix rho_m<=r<=2 and K=1/(r-1). Then K>=1. The leaf calculation can be written explicitly as

    r^(m-1)(r-1)>=1
    => r^m>=r/(r-1)=1+K
    => r^m-1>=K.

For any complex z of modulus r and a leaf exponent h>=m, the reverse triangle inequality gives |z^h-1|>=K. At an internal vertex with d>=1 children, all exponents h>=1 and the inductive child bounds give

    |Q_v(z)| >= r^h K^d-1 >= rK-1 = K.

The inequality K^d>=K uses K>=1, which explains the upper endpoint r<=2 in this part of the argument. It is not silently applied for r>2.

For r>=2, the separate modulus-at-least-one induction is valid at both leaves and internal vertices. Together the two inductions exclude zeros on or outside |z|=rho_m. The final root inequality is therefore strict, even though the lower bound for |Q_v(z)| may be attained at some boundary points. For m=1 the first interval is the singleton r=2, which is harmless.

The proof works for every finite tree with the stated exponents, including arbitrary branching and repeated formal shapes. It does not use primality. Every child subtree retains the same leaf minimum, so induction covers all vertex polynomials. A forest product introduces no new roots.

For m=3, evaluating r^2(r-1) at 3/2 gives 9/8>1, proving rho_3<3/2 exactly. No decimal root approximation is needed.

## 3. Leading coefficient and the entire specialization

For W>0, the already reviewed identity

    L(Z)=[U^W]P_D2(Z,U)=Z^H(A) product_T Q_T(Z)

retains every complete pure component outside the charged ancestor closure. Its nonzero roots are precisely roots of the pure component polynomials, with multiplicities. Applying the m=3 bound is valid. Its possible zero roots also satisfy the same disk bound.

The W=0 and empty-forest cases are stated separately in the manuscript. If W=0, the full polynomial is pure. If the forest is empty, the polynomial is 1. No missing charged ancestor set is assumed to be nonempty.

For the full specialization F_v(Z)=P_v(Z,5), the charged-leaf calculation is correct:

    5r-1 >= 1/(r-1)
    <=> (5r-1)(r-1)>=1
    <=> r(5r-6)>=0
    <=> r>=6/5, for r>1.

Since (6/5)^2(6/5-1)=36/125<1, rho_3>6/5. The charged leaf therefore satisfies the same K bound throughout rho_3<=r<=2. Internal factors 5^w can only increase the lower bound before subtracting one, and the earlier induction applies unchanged. The r>=2 argument also remains valid.

This proves the disk for all charged or uncharged vertices in the actual 3-free binary forest, not merely for its pure components or its highest-U coefficient. The manuscript correctly separates this m=3 charged-tree statement from the general m pure-tree theorem. In particular, it does not claim that the threshold 6/5 is automatically below rho_m for arbitrarily large m.

## 4. Fixed-point prime-value irreducibility

For any complex alpha with Re(alpha)<3/2, the identity

    |2-alpha|^2-|1-alpha|^2=3-2 Re(alpha)>0

is exact. If a nonconstant integer polynomial A has all its roots in that half-plane and A(1) is nonzero, factoring over the complex numbers and retaining the absolute leading coefficient on both sides yields

    |A(2)|>|A(1)|>=1.

This implication does not require A to be monic. Both the strict inequality and the integrality of A(1) are essential. A factor Z-1 has evaluation 1 at 2 and zero at 1, so it must not be included in the same conclusion.

For each actual tree polynomial F_v, h_v>=1 gives F_v(0)=-1. Hence F_v is primitive. Removing the exact full multiplicity k_v of the monic factor Z-1 gives an integer polynomial G_v with constant coefficient +1 or -1, so G_v is primitive too. It satisfies

    G_v(1)!=0,   G_v(2)=p_v,   degree G_v>=1.

The last assertion follows because a primitive constant quotient would have absolute value 1, whereas its evaluation is the ordinary prime p_v. Every root of G_v inherits the disk bound and hence the required real-part bound.

If G_v factored nontrivially over Q, Gauss's lemma would supply two nonconstant integer factors A,B. Neither vanishes at 1. Each has roots among the roots of G_v, and therefore both |A(2)| and |B(2)| are integers at least two. This contradicts |A(2)B(2)|=p_v. Thus G_v is irreducible over Q, including the exclusion of repeated nonconstant factors after the Z-1 factors have been removed.

The argument uses the prime value of a single actual vertex polynomial. The full source polynomial usually has a composite value at 2 and is not asserted to be irreducible. Likewise, the highest-U coefficient is not assigned a prime value.

## 5. Charged-root and pairwise-coprimality consequences

If the vertex v itself has w_v>0, then

    F_v(1)=5^w_v product_u F_u(1)-1 == -1 mod 5.

It cannot vanish. Thus k_v=0, and F_v itself is irreducible. The manuscript explicitly restricts this assertion to charge at v. Charge somewhere in its descendants would not justify the congruence at the root and is not substituted for the stated condition.

Every G_v has positive leading coefficient, is primitive and is irreducible. If G_v and G_u shared a nonconstant factor over Q, they would be associates. Primitive positive-leading normalization then makes them equal. Evaluation at 2 would give p_v=p_u, contradicting the distinct actual prime labels. Consequently the G_v are pairwise relatively prime for all distinct vertices, including ancestors and descendants, and in particular for distinct source roots.

Writing K=sum_r k_r over source roots, the exact polynomial factorization

    P_D2(Z,5)/(Z-1)^K = product_r G_r(Z)

is therefore squarefree over Q. Irreducible polynomials over Q are separable, and the distinct factors do not repeat. This statement follows from the recursive tree encoding itself. It does not identify that polynomial with Z^a+1 or any scaled version of it.

## 6. Exact scope of the positive result

The results are valid for actual odd-e exact balances, so they apply unconditionally to that branch of the literal H2. They do not require e>=41 or any bound on total five-charge. An even-e exact balance may place 3 in D2, and then the pure-leaf minimum used here can fail. The known (a,e)=(18,4) example is therefore no counterexample to the asserted odd-e theorem.

The disk still permits positive real roots between 1 and rho_3. It does not establish the earlier useful real-root exclusion above one. It also gives no upper bound on degree, the size of the charged ancestor set, the number of pure components, or the multiplicity of Z-1. Irreducibility and squarefreeness alone give no such degree bound. The numerical equality at Z=2 with a binary source is never used as a polynomial identity.

Thus the manuscript provides a rigorously proved structural strengthening on a real branch of the original problem, rather than another bounded-complexity hypothesis. Its remaining limitation is explicit: the degree and source-exponent bounds needed for H2 have not been deduced.

No finite numerical root experiment was needed for this review; the inequalities hold for every finite size by induction. No new Lean execution, formal acceptance, or GitHub mutation was performed. No mathematical correction to the final hashed manuscript is requested.
