# CORE_FANS quotient-to-Grassmann normalization (PaperInputs #4 only)

Sources: CORE_FANS §1, invoking POLES §1; actual block equations are
SmallWideCoreCotangent149, SmallWideCoreVariations149. The new results
do not use any unchecked catalog rows.

Fix independent literal rank-one columns B(z), a surjective quotient F
at the seed z0, and assume ker F = span(B(z0)). For each selected row i
the map F_i is injective. At im F_i, the Grassmann tangent is Hom(im F_i,
V/im F_i). Pulling it back via F_i identifies its trace dual with maps
T_i : V → Y such that T_i F_i = 0. Extend T_i by zero for unselected
rows. A cotangent annihilator then pairs to zero with the change
A ∘ F of quotient basis, for every endomorphism A of V. Pairing with
matrix units gives F ∘ T = 0, hence T = B(z0) β. The vanishing of the
unselected T_i and T_i F_i = 0 give exactly hrow/hsel. Lean:
core_normalize152, with literal quotient and no unrestricted tensor rows.

For product factor velocities (u,v), a compatible quotient derivative Q
satisfies Q B + F dB(u,v) = 0, with dB the true product derivative.
Expanding trace(Q T) using T=Bβ gives minus LiteralVariations149,
term-for-term. Gauge equations follow by testing Q=AF, u=v=0.
Vanishing for all lifted product velocities gives the two further
equations of LiteralCotangent149. Injectivity of all ordered systems
now kills β and T. Lean: core_no_cotangent152.

Explicit actual chart for this reduction, over C: take a fixed J left
inverse to B(z0) and use
F(z)=F [I - B(z)(J B(z))⁻¹J]
in the nonvanishing neighborhood of z0. This is equal to F at z0, kills
B(z) identically, and stays surjective on an open. Fix a factor curve
with given first velocity (u,v) and differentiate this section. A
compatible Q differs from its derivative by a map killing B(z0),
hence factors as A F (the kernel is the exact radial span). This
difference is the derivative contribution of postcomposing the
section by I+tA, still invertible near the seed. Thus the compatible
jets characterize the actual local quotient chart's tangent velocities.
This analytic chart identification is given here on paper, not claimed
as Lean verified. CORE_FANS finite catalog coverage, scalar reserve
attachment, and #4 GridSpan are also not proved by the modules here.

No native_decide, added axioms, or #13 dependency.
