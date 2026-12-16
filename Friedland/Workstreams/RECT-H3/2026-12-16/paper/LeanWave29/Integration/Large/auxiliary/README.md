# Free third factors need not be frozen

EquivariantGraph28 constructs a polynomial graph for any list of free
auxiliary variables with a permutation action covering the outside-label
action. It meets one prescribed nonempty principal open and respects the
action everywhere. The proof chooses a free orbit in that open and uses
the orbit delta polynomial to recover the chosen auxiliary point. No
dominance of the graph on the larger parameter space is assumed.

AuxiliarySpace28 applies the graph to both the pointwise contact
condition and the finitely many relabelling conditions at once. This
reduces the augmented situation, including genuinely variable third
factors, to no_contacts28. Symmetry is needed only for the actual
containing space on the full augmented configuration, not after
freezing auxiliary coordinates. These parameters must be free; no
assertion of such a graph over arbitrary constrained auxiliary schemes
is made. The geometric and numerical hypotheses of no_augmented28 remain
to be verified on the actual defect.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv and Monad, and imports as
in INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
