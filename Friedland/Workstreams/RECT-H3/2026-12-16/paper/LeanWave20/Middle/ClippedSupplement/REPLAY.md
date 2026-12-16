# Exact Wave 18 lower-tail reduction: 200 to 184

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Base 061c3483ce3c8a62fb0d5ce2713580d251ffb826. Requires the preceding
ClippedSplit packet (SHA256SUMS digest
632dc030b31f1096f882b67a8e8c14870c266ff47b1668c57968fbb034fad9a6),
the Q13 terminal and PencilWideGate. See INPUT_SHA256 for direct source
hashes. The namespace of the new declarations is
`RectangularH3.Packet.SplitClip`.

* MidSplitClipExtra0 and Extra1 check the final two auxiliary slot plans.
  Extra0 separates the ten words from a sparse slot assignment before
  evaluation. This avoids making every scalar field decode a 35,088-digit
  integer. Its proof is on the transposed format; Proof0 swaps back.
  Both arithmetic checks have empty axiom sets. Proof0 and Proof1 produce
  actual `GridSpan` witnesses at (21,53,134) and (24,24,51).
* Roster records the 200 explicit prior triples, the eleven certified
  triples (Q13 terminal, eight primary, two extra), and the 189 surviving
  triples. Lean checks the literal filter equality, list lengths and
  membership of all eleven. Residual proves actual grid witnesses for
  those eleven and `GridOn prior ↔ GridOn residual`.
* Wide tests `ShortPencil.Wide.Certified` (all three orientations), on
  the *189*, not the 200. The reflected exact accepted list consists of
  (16,44,70), (19,33,64), (20,44,98), (21,39,68), (24,24,82).
  `accepted_grid` applies the geometric pencil theorem. `remainder_iff`
  is an equivalence between the explicit 200-key obligation and the
  explicit residual filter, whose length is kernel-checked to be 184.
  No solved triple from the first reduction is counted twice.

The result is relative to the named Wave 18 input list. If using the
earlier 26,230 / 26,430 lower census, the additional 16 distinct keys
give 26,246 / 26,430. The prior census and injectivity of the external
list are not needed to prove `remainder_iff`; this packet does not prove
that prior was exhaustive for smallLower, or that the 184 are unresolved
by all possible methods. This is not an unconditional proof of H3.

Verify `sha256sum -c SHA256SUMS`. With the prior compiled paths and this
directory on LEAN_PATH, build serially and replay new declarations:

    while read -r m; do
      lake env lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
    done < ORDER
    LEAN_NUM_THREADS=1 lake env leanchecker -v $(cat ORDER)

Kernel logs record Lean's checker replay **against imports**, not another
implementation or a from-empty-environment verification of Mathlib.
The first log covers all eleven modules of the preceding packet.

In a scratch copy, run `python3 roster.py` then
`python3 pencil.py > out`. Compare out with pencil.log, all generated
Lean sources and unresolved20A/B with their originals. This independent
arithmetic reproduction distinguishes the axis tallies (5,0,0);
Lean checks the exact union using the real three-orientation predicate.
