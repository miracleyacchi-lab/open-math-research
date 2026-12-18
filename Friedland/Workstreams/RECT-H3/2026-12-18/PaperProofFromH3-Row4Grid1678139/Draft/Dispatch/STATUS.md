# Item 4 finite lower band: paired catalog dispatch (unverified Lean)

The existing `SmallWideDispatch149.Row4Work149.finiteNear` expects
`Late full a b c → a≤24 → 65≤b → b≤599 → c+6≤2*L a b → Goal a b c`.
`Goal` is definitionally `GridSpan a b c (expected a b c)`.
The new `NearPairedCases192` specializes **only** the 102 pinned paired
keys, without assuming they exhaust the finite-near band. Generic
`NearChunk192.cons` binds a certificate to its exact tuple; the same
proof infrastructure handles all 18 chunks of at most six records.
The initial 3-certificate chunk has the exact names from separately
checked closed-format modules, not guessed aliases. Other chunks take
only actual fixed-format proofs and no rank hypotheses.

`NearFiniteDispatch192` also routes the seven checked plain cases, each
successful strict pure selector, and checked fast/sharp arithmetic
inputs via their actual existing soundness lemma signatures. It supplies
the finiteNear field, if the domain is classified into available routes,
and explicitly applies the existing Row4Work149 equivalence for the
final row. Before it may be used for all finiteNear:

- Finish the 99 remaining full paired GridSpan theorems from this
  snapshot. No receiver-local certificate is accepted as GridSpan.
- Prove a sound exact coverage selector for the finite-near residual
  around those 102+7 exceptional cases, including the original
  canonical/div/four/MIX/REP/slack/shifted routes not automatically
  included by pure/fast/sharp. Add sound constructors for uncovered
  routes, especially common-configuration assembly of MIX/REP, rather
  than assume the input classifier. Original selector replay is
  arithmetic, not Lean. For a≥13 its gate census is canonical 297452,
  G49B/div 104646, four 1524, pure splits 382684+1747, MIX 311896,
  REP 1063027, targeted slack 7, shifted REP 10078, and 109 residuals
  replaced by 7 plain+102 paired. These are original assignments,
  **not** counts of cases still unproved by overlapping newer gates.
- To close row 4, populate `markedAtlas`, `narrowFans`, `nineWide`,
  `lowerSeamWide`, `coreFansWide` separately; dispatch has not done
  these geometries or changed their thresholds.

Replay source: `python3 mkdispatch.py PATH/TO/catalog.jsonl` uses the
102-entry output at exact pinned receipt script/tape (1660eff1a996e3ec08a68beabc19a621409667b0).
It checks strict H3 eligibility, charged near conditions and expected
rank. `python3 mkchunk.py 0 chunks.json checked_names.tsv` emits the
available three-certificate module; chunk 1 correctly refuses to
emit until its concrete theorem names are provided. One Lean module
per additional chunk suffices once the certificate imports exist.
Check `sha256sum -c SHA256SUMS`.

All new Lean sources are **drafts**. No Lean process was started, no
paper or repository was altered. The exact tuple membership and
hypotheses must still be elaborated and independently replayed.
