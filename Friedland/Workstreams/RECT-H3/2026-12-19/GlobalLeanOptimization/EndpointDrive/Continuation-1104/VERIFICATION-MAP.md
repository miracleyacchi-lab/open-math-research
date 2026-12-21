# Source, grade and restart map

- Latest unconditional root: [OfficialAfterA17FifthD9AndD71104](Verified/CurrentOfficial/OfficialAfterA17FifthD9AndD71104.lean)
  ([strict](Verified/CurrentOfficial/OfficialAfterA17FifthD9AndD71104.strict.log),
  [independent](Verified/CurrentOfficial/OfficialAfterA17FifthD9AndD71104.kernel.log),
  [accepted hashes](Verified/CurrentOfficial/OfficialAfterA17FifthD9AndD71104.accepted)).
- Confirmed new live endpoint removed and D8 still live: [source](Verified/CurrentOfficial/Case3aD7LatestLive1104.lean),
  [strict](Verified/CurrentOfficial/Case3aD7LatestLive1104.strict.log),
  [independent](Verified/CurrentOfficial/Case3aD7LatestLive1104.kernel.log).
- D7 all eight color inputs, literals and rank plateau: [replay manifests](Replay/D7),
  [unconditional endpoint](Verified/D7/Case3aD7AllColours1031/Case3aD7AllColours1031.lean),
  [critical plateau](Verified/D7/Case3aD7FixedRank1031/Case3aD7FixedRank1031.lean).
- High Case3a: [latest real failure](Diagnostic/LatestHigh/strict.log),
  [observed run](Diagnostic/LatestHigh/replay.log), [resolved input pins](Diagnostic/LatestHigh/ACTIVE-PINS.tsv),
  [separately verified route](Verified/HighA5). The latest D7 root has not integrated full height.
- D8: [same actual chart](Verified/D8Input), [all introduced slices](Verified/BandCarry),
  [literal equations and conditional GridSpan](Verified/D8Bridge), [C-only trace/replay](Replay/D8).
- BAND: [verified scope restriction](Verified/BandScope/BandScopeOnArchivedStrip1104.lean),
  [scope census](Replay/BandScope/census.log), [pilot archives](Replay/BAND). Census is an
  arithmetic catalogue intersection, not Lean verification of all tuple ranks.
- G29: [both 456 exits](Verified/G29), [22 receipts, input hashes and restart](Replay/G29).
  Split binary pieces rejoin in ascending lexical order. 488-generated-only has no acceptance.
- HIGHER: [verified private/shared ingredients](Verified/Higher), [exact outstanding native contact inputs](Replay/Higher).
- New acceptance uses the unchanged mathlib pin, Lean 4.33.1, strict plus
  independent kernel, and standard axioms only. Selected failures are in Diagnostic or Pending,
  not counted as accepted results. No official submission.
