# Paper-to-Lean boundary check for rectangular H3

[PAPER_MAP.md](PAPER_MAP.md) aligns the mathematical proof at fixed
406860f and the relevant TWELVE package at 1660eff1 with the actual
Lean theorem statements and the remaining obligations. PINS.tsv is
the exact Git-object and SHA256 index, not a new verification receipt
for a geometric lemma. It was matched against the indicated fixed
Git trees; the downloaded paper text is not duplicated here.

The three narrow fields are already filled by typed Lean theorems.
Their paper routes rely on the named simultaneous constructions,
but the existing Lean family outputs are sufficient for assembly.
The earlier smallDeficit and smallWide candidates do not close their
literal full fields. This audit identifies which already-written
mathematical arguments should be ported before spending compute on
new individual witnesses.

To reproduce the finite arithmetic split, without any new rank test:

    sha256sum -c --quiet SHA256SUMS
    python3 -B domain_count.py > /new/domain_count.json
    cmp domain_count.json /new/domain_count.json

This arithmetic inventory is not a new Lean result or a check of
every proof in the archived manuscripts.
