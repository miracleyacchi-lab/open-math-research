# P37 exact binary recovery (no Lean run)
Fixed commit 37262c215f3609d7df60dfcd04c972099412ed9e, repo
miracleyacchi-lab/open-math-research, under
Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive.

## Restored byte-for-byte
- Continuation-0203/Archives/Official-P37-0203.tar.gz (246f44efe855c93e3b6e69dc0d620eb1a64c46792457203d135913a1806c0e42);
  P37 OfficialD2AfterG290203.olean 7089968be3c051e523bacae9b8e50d726ee1a954fd5fe07739e58875fe99eb73, all four receipt entries checked.
- Official-P36-0203.tar.gz (ac5e65980df6dd72dba2e7c916bafcfe0caf3d83bf31ef597e562dd7fc283498);
  P36ExactD2AfterG290203.olean d56748fa31e97fd97630d08876b2f4cfa18444c78ad0588ad59dea9ffe1a0f71, four checked.
- G29-official-object-0203.tar.gz (80e84e60f15553c8cf7cbb665b5f8d97bef68eb48d8ff8e78388a32551428373);
  OfficialG29AfterP350203.olean 41554864ef1f2dbadd9246889a9fed084d2e860b0f90aaf925f9051bfa0c9c83 checked.
- Continuation-0027/Archives/Endpoints-0027.tar.gz, parts00–01 (3f939821268568fce20f17537909aca6f45eab1e9e55eb041445f03ed318f4ad);
  OfficialBandAfterP340027.olean 22e1b9c4e18e1a1e283c3f76823d06f4ab32a272eedce3ae186f2087a9cb6336 and P34LiveAndExactD20027 both paired receipts.
- Continuation-0113/Archives/Audit-0113.tar.gz, parts00–01
  (79cd9e3ca062b24c9e98711775470b9ed14ce58023720eb86067fe29aa007f2a);
  includes P35ExactD2AndG290113 direct import of P36; all four checked.
- Continuation-2342/Archives/Cumulative-2342.tar.gz
  (c7c8c1b674bf20d5b6eda1c9be681b33bcbf52ca90ffc0931f6327831ad5d77c);
  OfficialMixedD2Literal2342 with four checked, exact fixed Strict/K overlay path files extracted.

## Exact first still missing closure
P37 -> P36 + GF5ShardF42566Grid.
P36 -> OfficialG29AfterP350203 + P35ExactD2AndG290113.
OfficialG29 -> OfficialBandAfterP340027 + CyclicAllLiteralRoot0134.
P35ExactD2 -> P34LiveAndExactD20027 + OfficialBandAfterP340027.
OfficialBand -> OfficialD2SecondPressure0005 + BandLowerGridComplete0027
+ Case3aLowRoute.
P34LiveAndExactD2 -> OfficialD2SecondPressure0005 + P33LiveBandAndG290027
+ OfficialD2FirstPressure0005 + D2ExactP320005.

- GF5ShardF42566Grid plus its actual 42566 data: Continuation-0203/Archives/
  GF5-42566-Grid0203.tar.gz parts00–15 (24942ad7115f4b8ca39970b3911f87acb20a0348ee0581440d3bb24a44d73ab6).
  Not interchangeable with 42772; not yet materialized.
- CyclicAllLiteralRoot0134: Continuation-0203/Archives/G29-all25-objects-0203.tar.gz
  (d8e38cf33bcc046b05c7200afc20545114ac312a81f4af9c978d2945b3290121),
  part31 exists, part39 absent. Its matching all25 receipts archive and
  Cyclic/ACCEPTED-SHA256SUMS pin each literal module. Cyclic and G29 0134/0113
  base modules also appear earlier in the original replay order.
- BandLowerGridComplete0027: Continuation-0027/BAND bundle parts00–13
  (fada9252ddfaab58cad435e1c2448d55b0533f39db67b4c34cfb8d2efbd6ac5a);
  resolve exact BAND-relative replay location after extraction.
- 0005/Archives/General-0005.tar.gz parts00–04
  (4e8bedba5533affb5aed10f3881257d9eafb4e837a1b025f95d7066abf155c99)
  contains the earlier D2 sources/receipts, check exact P33 and Verified paths.
- Case3aLowRoute and the older 1031/1104 P-series foundation remain missing.
  A bare pinned Mathlib install does not provide these research objects.
- Strict path resumes the 2342 recorded sequence and all its canonical old
  research roots; see extracted Cumulative/STRICT-COMBINED-PATH.
  K path ends in 2232/merged-k-regular after the pinned Cumulative/K dirs;
  missing locally and not a literal archive in 2232 ARCHIVE-SHA256SUMS.
  Preserve local resolution precedence; in particular don't let legacy
  SIX_ONE shadow its previously pinned overlay.

## Transfer status
Exact small archives copied from the GitHub connector and decoded locally,
using bounded segment files for split P35/Audit. Large bundles remain not
restored. Direct raw GitHub HEAD timed out; shell here-string transfer worked
for small archives. No Lean/leanchecker, build, refs or official submission.
