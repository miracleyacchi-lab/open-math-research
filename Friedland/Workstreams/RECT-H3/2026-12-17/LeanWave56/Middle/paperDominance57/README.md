# Algebraic separation from actual normalized record arcs

The checked terminal `RectangularH3.PaperDominance57.separates` says:
over an infinite field, if every direction at one center b has a
common-denominator rational curve contained in the actual record set S,
then no nonzero polynomial vanishes identically on S. Each curve has
coordinates b_i + t*q_i(t)/d(t), where d(0)=1, q_i(0) is the chosen
direction, and its membership proof holds whenever d(t)≠0. This is
the polynomial-separation formulation of Zariski density. No claim
that an arbitrary set S has these arcs is made.

The formal proof translates by b using bind₁ (which preserves
nonzeroness), chooses the least nonzero homogeneous component H_m,
and finds an assignment v where H_m(v)≠0. For the actual arc in that
direction, it builds an ordinary polynomial g(t) by clearing the
common denominator through total degree D and factoring out t^m
in the homogeneous decomposition. Its value at zero is H_m(v).
At nonzero t where d(t) and g(t) are nonzero the initial polynomial
does not vanish on that record. Infinitude excludes the roots of
X*d*g. No analytic derivatives or sampled ranks are used.

## Exact place in the paper and required geometric inputs

Frozen sources: WIDTHFREE_SECOND §1 at 770ee67351d44ac9d36489d8f7579c205863e9e1
and MARKED §§1–5 at 86a6ee8426471beec4089b22aa4eda229bd8e4aa.
Use the actual pair-product quotient, a fixed *shared* basis of the
record domain D, and its inclusion i into the full pair space.
The paper uses all quotient bases and domain automorphisms that
preserve every D_i and fix the crossed cells pointwise.

1. At one actual centered configuration choose the kernel product
   columns B and a fixed complement S₀ with coordinate rows P,Q
   (PB=1, QB=0, PS₀=0, QS₀=1, BP+S₀Q=1). Use the already checked
   FixedQuotient56 identities. Vary ordinary factors linearly;
   retain the marked products unchanged. Then their literal products
   form B(t)=B+tC(t), with the displayed polynomial chord from
   product_path, not hypothetical independent quotient directions.
2. Write U(t)=P B(t) and d_B(t)=det U(t); its value at zero is one.
   On the nonzero determinant chart the common quotient is
   Q(t)=Q−t K(t)/d_B(t), with polynomial matrix
   K(t)=Q C(t) adj(U(t)) P. This is the response_clear/slope_eq
   identity; the common kernel and complement are reconstructed
   by chart_reconstruct. K(0)=Q C(0) P. Polynomiality of U,
   determinants and cofactors must be instantiated on this
   actual curve to produce the ArcDirections inputs in Lean.
3. For any codomain infinitesimal L₁ take L(t)=1+tL₁. For an allowed
   domain infinitesimal E take R(t)=1+tE on D. If E preserves
   every D_i and vanishes on the crossed cells, R(t) preserves
   each D_i and fixes the crossed cells whenever invertible:
   inclusion and injectivity imply equality of each finite
   dimensional subspace. Both determinants have value one at zero.
   Do not require invertibility at values outside the chart.
4. The actual record is F(t)=L(t)Q(t)iR(t). Subtract F(0)=Qi, factor t:
   the numerator over d_B is the polynomial matrix
       d_B (L₁ Qi + Qi E + t L₁ Qi E) − L(t) K(t) i R(t).
   Its value at zero is L₁ Qi + Qi E − Q C(0) P i. Multiply both
   numerator and denominator by det L(t)·det R(t) so avoiding its
   zeros guarantees all three chart conditions. This does not
   change any value at zero. Flatten the shared record entries
   to σ (not a separate set of coordinates for each marked domain).
5. For ArcDirections the displayed *one common linear map* from
   ordinary factor velocities and the two allowed basis changes
   must be onto at one actual specialized configuration. In MARKED
   §2 its cotangent annihilator decomposes via PaperRecord55:
   post-action -> Q*T=0 -> β expansion in the actual kernel products;
   pre-change at private cells -> their paired row equations;
   owner motion -> β kills the two literal tangent arms by
   owner_motion_trace and common_linear_motion. There is no private
   constraint at a crossed cell. MARKED §§3–5 are needed to
   force all ordinary β=0 at one compatible actual configuration
   and then remove fixed diagonals. Nonempty rank opens for separate
   pair tests can be intersected only in the actual common factor
   parameter space, as the paper requires. The WIDTHFREE_SECOND
   common-core and scalar-reserve route must likewise prove its own
   realization hypotheses. This last geometric surjectivity step
   has not been proved by the new algebraic lemma.

This makes the logical boundary precise: the verified theorem
consumes actual normalized rational arcs; turning these coordinate
formulas and paper specializations into a single ArcDirections
witness, the subsequent contact bounds, and unrestricted H3 remain
open. This packet adds no finite-case count and no premise
that a full abstract record has been realized.

## Check

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Existing cache only, existing shared guard, stdin compilation
with warnings as errors (3.61 s, 2,194,616 KiB).
Both printed axiom sets comprise propext, Classical.choice, Quot.sound.
No independent replay or .olean output.

    sha256sum -c --quiet SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --stdin < PaperDominance57.lean
