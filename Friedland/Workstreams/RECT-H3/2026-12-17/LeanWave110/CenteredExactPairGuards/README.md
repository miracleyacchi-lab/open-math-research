# Exact CENTERED scalar guards: paired packets, padding, and the grid

The principal theorem grid_of_paired_counts (CenteredPairedCounts151.lean)
uses only the two genuine per-slot packet loads and the derivative
demand D ≥ eK − N, where N is the count of original exterior labels in
the receiver's bank. Its numeric inputs are literal packet counts,
not a full tangent rank, an assumed common point, artificial support
bars on mixed tails, or an arbitrary additional label. Exact counting
in CenteredBudget149 proves that this demand is precisely the total
capacity guard for the prior unreserved-filler theorem. The ordinary row
of each reserved label counts once even if more than one derivative
token goes there. CenteredPaired150 formally constructs the paired
placements from two permutations, shifting the first right and reversing
the second within its allotted starting slots. This is the paper's
opposite order with zero padding.

The older partial-book theorem automatically takes enough unassigned
inactive exterior labels for the remaining vacancies. The original
physical slot and shared genuine tangent rank proof then yields GridSpan.
The role of the original analytic limits is unchanged. No finite
endpoint was added or reverified in this release.

No assertion is made that all allowed numerical parameters pass the
two scalar guards, that label counts in an arbitrary Bank exhaust the
ambient roster, or that all Section 2 masks have been checked in Lean.
The canonical and quadratic branches and the full PaperInputs.centered
coverage remain separate.

Replay dependencies: fixed research revision
2117b20158b2beeddd07840bb55528ef135f343a (Lean 4.33.1,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474), frozen
objects through CenteredFill148 from the preceding checked release.
Set H3ROOT/H3BASE/H3CENTERED as documented there. In a scratch copy
use sha256sum -c SHA256SUMS, then replay each entry of ORDER using run.sh.
All listed stages passed with only propext, Classical.choice, Quot.sound.
