# Linear coefficient layer of the actual joint record

Paper source: MARKED §2, first-gap-and-widthfree-third at
86a6ee8426471beec4089b22aa4eda229bd8e4aa, using the common record
of WIDTHFREE_SECOND §1 (770ee67351d44ac9d36489d8f7579c205863e9e1).

These results use a single quotient Q and literal products x_r ⊗ y_r.
The codomain elementary directions force Q*T=0. The kernel-span
equality then gives an expansion in the *same actual product list*,
with coefficients indexed by each owner and each quotient coordinate.
A private domain direction imposes exactly the induced row pairing;
vanishing of all ordinary coefficients kills T once the fixed
diagonals are excluded from the active support. The motion and trace
lemmas are the common linearized quotient equation and its pairing.

Not claimed here: the geometric existence of a quotient with the
required simultaneous differential, full dominance, the contact
inequality, or a new H3 format. The rank-one owners, their common
quotient, and the stated kernel span remain explicit inputs. For the
next geometric step, choose a fixed complement S so [B,S] is invertible.
For actual varying rank-one columns B(t), work on the nonzero
determinant chart of [B(t),S]. Then Q(t) = pr_V [B(t),S]^{-1}
has the actual moving kernel, and its derivative is -Q C P.
Here C is the genuine column derivative and P is the left coordinate
inverse of the original B. This still needs formal differentiation
and the actual MARKED packing proof that kills all ordinary β.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Ordinary Lean accepted the stdin source with warnings as errors on the
existing shared guard with the same headroom and termination criteria.
No .olean or isolated dependency replay was made in this read-only run.

    sha256sum -c --quiet SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --stdin < PaperRecord55.lean

Use the shared memory guard for future checks. All printed declarations
use only propext, Classical.choice, Quot.sound.
