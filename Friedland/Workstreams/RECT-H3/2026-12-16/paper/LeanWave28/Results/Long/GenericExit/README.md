# Elimination of the outside-evaluation hypothesis

Companion to OwnerUniform27. The common Gram and incidence principal
opens, which may have arbitrary complex coefficients, are intersected
before choosing a single tuple. The finitely many coefficients can be
absorbed into a countable domain. A transcendence basis in the uncountable
target is infinite, since otherwise that target would be countable.
Specialization at independent elements therefore avoids the nonzero
polynomial cutting out the bad locus. Restricting scalars to the rationals
retains independence.

For each profile selected in the actual owner limit, this construction
then gives `OutsideEvaluation` even though the cuts can move with all the
marks. The result is a contradiction under the stated numerical tests,
not an assertion of those tests, and does not assume that distinct charts,
basis changes, or different limiting profiles are mutually independent.

**Open.** A failure of the target must still yield the stated profile
or marked-incidence hypotheses with certified numerical tests in the
range of application. This is not a proof of largeFirst or the official H3.

**Replay.** Lean 4.33.1 with mathlib 0df444a360eaa60ab8c11dca51a86af692955474;
the pinned Mathlib.Data.Finsupp.Encodable, Mathlib.Algebra.AlgebraicCard
and Mathlib.Analysis.Real.Cardinality imports (and their transitive
dependencies) were built from that source where absent in the partial
binary cache, with a private import overlay. Prior local imports are
ContactOpen, FortyEightJetExit25, OwnerUniform27 and their dependencies.
With the modules on LEAN_PATH, from the packet directory:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3550 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
The binary hash is a build receipt, not a portability requirement.

INPUT_SHA256 lists the resolved project-source dependency closure by module stem, excluding mathlib and the packet’s own modules. The local module names keep their wave-of-origin suffix.
