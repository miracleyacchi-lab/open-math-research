# Compressed scoped residual tally after A15 and priced tickets

This is **C bookkeeping, not a new Lean proof**. It combines the
seven individually accepted packed batches with the distinct keyed
theorem PairPlateaus42, all under the earlier wing47 gate. It does not
assume geometric existence based on the arithmetic calculation.

- Reference upper-wing list: 18,660 exact keys / 95,365 strict formats.
- Prior five checked batches: 2,644 keys / 8,518 strict formats.
- Early54PaidFirst: 155 keys / 983 strict formats (A13/A14).
- Early48BatchA15G00: 1,229 keys / 4,270 strict formats (A15).
- PairPlateaus42: three other keys / 12 strict formats.
- Disjoint accepted union within this previous list: 4,031 keys /
  13,783 formats. Relative complement: 14,629 keys / 81,582 formats.

This is not a global count of unresolved proofs. Other proved
constructions may apply to some entries. Each key means
(a,b,E); the upper endpoint hi = floor((ab-E)L/E), and
the lower endpoint for this upper strip is the maximum of b+1,
2L-5, and floor(((ab-E)-1)L/(E+1))+1. Each key is a strict
nonempty interval at a single expected rank. Under a=13–24,
a≤b≤64, the early strip and the three interior fields are separately
proved and not represented here. The proof still requires the
quantified global outside-region branch. No conclusion on arbitrary
widths follows from this finite roster.

Reports/MASKS.tsv stores one unrestricted-size decimal bit mask per
(a,b) covering exactly the scoped residue. Bit E represents that
deficit. The compact ~25 KiB file omits any redundant per-c row and
rebuilds every retained (a,b,E) by integer tests. This serialization
is not Lean's definition of the complement. Reports/BY_FIRST_AXIS.tsv
provides the per-axis counts. Reports/SUMMARY.json lists the exact
source/log hashes. A source's number counts only after its theorem
and axiom report exist and are content-hash matched.

With a copy of the original hash-bearing packets, run in this packet:

    sha256sum -c --quiet SHA256SUMS
    python3 -B recount.py /path/to/report47/Early47Report.log \
      /path/to/Plateaus42Verified \
      /path/to/pilot48/Early48BatchPilot.lean \
      /path/to/batch48A13G00/Early48BatchA13G00.lean \
      /path/to/batch48A13G01/Early48BatchA13G01.lean \
      /path/to/batch48A14G00/Early48BatchA14G00.lean \
      /path/to/batch48A14G01/Early48BatchA14G01.lean \
      /path/to/fees54packet/Early54PaidFirst.lean \
      /path/to/chartA15W54/Early48BatchA15G00.lean --out /new/audit
    diff -r Reports /new/audit

The tally references the earlier compilation packets' manifests rather
than re-running their Lean code. This tally is for exact de-duplication
and assignment of further work.
