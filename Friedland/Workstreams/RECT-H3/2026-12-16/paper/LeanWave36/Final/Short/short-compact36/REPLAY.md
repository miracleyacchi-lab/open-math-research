# Short rosters: one equality per initial remainder

This replaces the **intermediate deletion proofs**, not their underlying
full-grid witnesses. Retain the old archives for provenance; do not
include their twelve drop modules in a build using only the compact route.
The a=10 and a=12 prefix reductions use exactly the same direct terminal
lemmas, in the same order. They reuse ten_remainder_exact27 (seven entries)
and twelve_remainder_exact27 (nine entries) once each. No new computation
of the earlier large filtered lists is required. The new reductions use
ordinary list membership elimination, so all duplicates and ordering are
handled by the proof, not by external set arithmetic.

SubmissionWave36.ten_pair36 leaves (b,c)=(133,136),(154,155).
SubmissionWave36.twelve_pair36 leaves (120,124),(139,141).
These are exact iff statements at the old lists. Neither is claimed as a
complete strip, a PaperInputs field, or an official H3 submission. The
later GridSpan certificates must be supplied in the indicated order to
pairSeeds before use of the existing ShortOriginalBridge28 theorem.

Inspect INPUT_SHA256 for external import sources (flat names). On Lean
4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, supply their
verified transitive imports on LEAN_PATH, including this directory. Then

    sha256sum -c SHA256SUMS
    while read -r m; do lean -j1 -M3500 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

The four #print axioms reports give only propext, Classical.choice and
Quot.sound. The three .olean hashes are local provenance only. This does
not replace independent kernel replay or the official checker. ROUTES.json
shows both old and new source boundaries. compile.log records the successful
guarded commands; an earlier arithmetic-only launcher could not locate
Target, so the full project import path was used instead.
