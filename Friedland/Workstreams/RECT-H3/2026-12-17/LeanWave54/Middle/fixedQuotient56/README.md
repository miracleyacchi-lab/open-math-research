# Actual fixed-complement chart and its removable first quotient

A continuation of PaperRecord55, for MARKED §2 (86a6ee8426471beec4089b22aa4eda229bd8e4aa)
and the actual joint record in WIDTHFREE_SECOND §1
(770ee67351d44ac9d36489d8f7579c205863e9e1).

Take initial owners B, their fixed complement S₀, and the two
coordinate projections P (to owners) and Q (to the quotient).
Let B(t) = B + t C(t) and U(t) = P B(t). In the determinant chart
where U(t) is invertible, use one quotient for every marked domain:

    R(t) = U(t)⁻¹ P
    Q(t) = Q − (Q B(t)) R(t).

Lean verifies R(t)B(t)=1, Q(t)B(t)=0, Q(t)S₀=1 under the stated
P S₀=0 and Q S₀=1 conditions, and the complete decomposition
B(t)R(t)+S₀Q(t)=1 from the original decomposition
B P + S₀ Q = 1. These are actual matrix identities, not independent
incidence assumptions. product_path proves that B(t) is the literal
rank-one family (x+t dx)⊗(y+t dy), with
C(t)=dx⊗y+x⊗dy+t·dx⊗dy.

If QB=0, slope_eq shows the difference quotient (Q(t)-Q)/t at every
nonzero t is exactly -H(t), where H(t)=(Q C(t))U(t)⁻¹P.
response_clear clears the determinant to give the adjugate numerator
and response_zero proves H(0)=Q C(0)P when P B=1. The paper derivative
therefore has candidate value -Q C(0)P with a denominator nonzero
at zero. What is checked is the exact chart, its rational difference
quotient, and that extension value. The analytic limit / HasDerivAt
is not in this packet. The current Lean cache did not already contain
the analytic derivative and matrix continuity modules; no extra
cache build was submitted. Realizing every MARKED coefficient
system and proving generic dominance and H3 remain separate.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474;
ordinary Lean source check by stdin, warnings-as-errors, guarded as
before, 3.6 s / 2,286,012 KiB. All eight recorded axiom sets are
contained in propext, Classical.choice, Quot.sound. No .olean,
independent replay or new parameter counts.

    sha256sum -c --quiet SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --stdin < FixedQuotient56.lean
