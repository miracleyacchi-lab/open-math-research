# CENTERED raw-mask arithmetic checker benchmark

Development only; no repository changes. All modes target the original exact
capacity threshold guards and demand for concrete actual paired receivers.
These are not stand-alone Plan/GridSpan conclusions.

- Old: old dyadic overlap verifier on original weights, repeated evaluation of
  edge incidence when validating sortedness/individual maxima/pair and demand.
- New: verify a cache of exact load lists once and run the old overlap checker
  on the cache; transfer equality back to the original raw weight functions.
- Fast: same cache justified by the exact head/tail prefix identity; direct
  pairing guard drops the requirement to prove sortedness and weight maxima
  separately. The single sum at every padded slot implies threshold guards.
- Table: validate the prefix table at zero and each consecutive entry once
  and use lookups rather than rescanning a prefix per evaluation. Table and
  literal weight cache data are untrusted; all are checked by kernel proofs.
- Compact: same checked prefix table, without literal weight cache or cache
  agreement proof; sum and slot checks evaluate the table formula directly.
  Main benchmark compares Old and Compact on the same actual raw outcomes.

Generation order:
1. From this directory run `python gen-new-bench.py /path/to/research "$PWD" a b c`
   for each of 25 75 155, 31 93 190, 47 141 323. The generator uses the fixed
   prefix of `reproduce_centered_receipts.py` and checks the original source SHA.
2. `python gen-fast.py ; python gen-table.py ; python gen-table-compact.py ; python gen-batch.py`.
3. Compile in import order (original dependencies from previous CENTERED audit,
   then CenteredCacheAudit, CenteredDirectAudit, CenteredPrefixAudit,
   CenteredPrefixTableAudit, each B<shape>, then each row module in isolation).
4. The actual guard uses Lean 4.33.1, mathlib 0df444a..., `-j1 -M3350
   -DwarningAsError=true`, shared flock and minimum MemAvailable 4,450,000 KiB.
   Independent `leanchecker -v <module>` repeats kernel verification. See
   actual *.compile and *.kernel logs for wall time, peak KiB, exits.

The aggregate benchmark compiles all three shape namespaces in one new
module on the same three imported data basemodules. It includes one
Lean/leanchecker invocation per aggregate module; single-row invocation
overheads and the one-time generic checker compiles are not included.
The sample consists of receiver 0 per format, not all receivers.
