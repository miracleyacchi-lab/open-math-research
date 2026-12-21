# D8 exact replay order
1. Inspect accepted receipts and validate their source/object/strict/independent hashes.
2. Retry only missing shards from `run-panel1.sh WORKSPACE`, under the usual guard.
   `D8LargePanel1Data1854` defines actual global columns 8–15. Each donor
   `D8LargePanel1Read*` reads 392 physical coefficients; `...Actual1854`
   joins without rechecking them. `...Word1854.hw` proves the packed
   right-row equation exactly once and can be imported for future row
   cohorts. `...R8To121854` imports the canonical old
   `Panel.R8To12.weight`. Do not reconstruct an unrelated weight tape.
3. `canonicalR8To12_two_panels1854` consumes the same named row across
   both panels and supplies the identity entry in the real lower-cell
   consumer's type for the covered rows and marks. It does not establish
   the lower-cell condition for other row cohorts. Use row splicing
   rather than equality tests on independent regenerated weights.
4. Small exact resume from row39 (one row mark-tail, then from40);
   old large panel0 from row58; `run-upper.sh WORKSPACE 39 58 K`.
   Neither initial accepted modules nor old panel0 coefficients are rerun.
5. Last successful start cut-off is a persisted historical timestamp.
   Move it only for an explicitly authorized resumed run.
