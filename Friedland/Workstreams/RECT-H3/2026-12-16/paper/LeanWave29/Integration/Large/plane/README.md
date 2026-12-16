# TORUS selected-plane independence, actual relation version

OwnerAxisMarks28 proves the marked-axis independence on each prescribed
list and c < r for every strict format. OwnerBlock28 and CombinedOwners28
analyze a *single* global relation, not merely local ranks. After absorbing
the selected radial multiples into the first velocities, dual first
coordinates show every combined second velocity lies in the selected
second span. The moving exposure tests reduce it to the owner's own
line. Independence of the second marks then kills each combined block.

JointOwners28 proves this yields p*d independent actual pair lifts
modulo all p selected radial labels, when p ≤ a, p+d ≤ b, and at one
label d true independent movements occur generically modulo its line.
The result applies to any prescribed p labels. For d=1 this requires
only strict grid failure, with no geometric hypotheses. PlaneInterface28
then derives no_owner_plane28: at exact size p*d=H+ρ the explicit
numerical PointTest and side conditions alone exclude those movements
for a given generic true-space dimension r+H, with w+d+2 ≥ a+b.

The numerical inequalities are not here established for every possible
H. S is the actual kernel-component space. For d>1, sufficient movement
must be derived for that space, not inferred from the dimension of an
unrelated conormal contact plane. No unrestricted H3 conclusion.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv and Monad, and imports as
in INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
