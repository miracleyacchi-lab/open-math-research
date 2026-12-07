# Review and claim boundaries

2026-12-07 JST.

## Outcome

No proof of the assigned H2, no unrestricted fixed-e finiteness theorem,
no global transfer bound, and no automatic uniform complexity bound was
established. The present package adds no finite exponent exclusions.

## Independent review

The root read the three complete technical reports and checked their
core formulas against the unchanged target and the saved original R2
declarations. A separate reviewer read the complete general-X report,
the complete fixed-e report, and the Japanese README.

The following arguments were checked:

- The selected-child path partition and the unconditional reciprocal
  tail bound, including the count of possible smooth leaf labels.
- Diagonal support extraction, downward closure and surviving-parent
  uniqueness, product continuity, and the distinct finite-limit
  contradictions for fixed e and for simultaneous exponent escape.
- The failure to preserve actual source provenance when parents escape
  to infinity. Such escape is not claimed to occur in a constructed
  family of exact solutions.
- Fixed-e reconstruction from the terminal source defect equal to one.
- The exact prefix-defect recurrence and its nonmonotone genuine-E
  control at e=1, explicitly outside H2.
- The exact signed-source factorization, coprimality, and cancellation
  of the normalized coordinate errors. Primality of those factors is
  not asserted.
- The distinction between arbitrary terminal antichains and nested
  full-solution chains in a prefix tree.
- The ESS theorem's fixed dimension, tuple rank, nondegeneracy, and
  fixed-equation scope, checked in the primary text.

One review correction was applied to FIXED_E.md: categorical wording
that bounded charge does not imply bounded width or pure complexity
was replaced by the precise statement that no such uniform bound has
been derived here. The missing bound is not claimed impossible.

The publication copies also repair relative links, distinguish the
ordinary part of a successor from the full successor, and distinguish
the original target declaration's blob from the reproduction file.
These edits do not change any formula or conclusion.

## Arithmetic controls

check_controls.py uses only Python standard-library exact integers,
fractions, and complete trial division for the small prime labels.
It verifies the e=1 and e=4 exact balances, the binary defect sequence,
the five global-defect table entries, and the locally admissible
enlarged forest with abundance greater than two.

Those checks falsify proposed intermediate assertions. They are not
searches for H2 solutions, are not new exclusions, and are not proofs
of an infinite statement. The reported controls have zero examples
in the e>=41 H2 domain.

## Source review scope

The current target is the declaration with blob
b9ea54b770ec502f2dc5884bfa3e4178546b9985.
The conditional complexity interface is the saved original R2 source
with blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6.

The starting shared ledger was
1d8d5ef96ff339b070869aad66f2cd9834e98cf3.
The concurrent boundary-two-edits append, observed in ledger
f878857e0c374dac38c4733d2475de5b6b08f431, was incorporated into the
scope audit; its original proof
4d03c8af017a64e84735247abe00d2c0ec345980 was read in full.
Its restricted conclusions are not represented as open, and its
unproved general edit-bound hypothesis is not silently assumed.

Graham and ESS were read from primary PDFs. DeBoer's primary identity
was checked, while his inaccessible primary pages were distinguished
from a third-party OCR transcription. Hargrave's original records
were inaccessible and no theorem was imported from secondary claims.
The source-specific Matveev report was read to check the definition
of the counted vertices; the original Matveev proof was not rechecked.
This is targeted source review, not an exhaustive reproof of the
entire archive or a literature-wide nonexistence claim.

## Formal and operational status

No new Lean compilation, kernel acceptance, official submission,
assignment change, lease operation, or external message was performed.
The package is an unsuccessful general-proof audit with explicit
mathematical deductions and failure points. It must not be cited as
an H2 completion or an increase in completion percentage.
