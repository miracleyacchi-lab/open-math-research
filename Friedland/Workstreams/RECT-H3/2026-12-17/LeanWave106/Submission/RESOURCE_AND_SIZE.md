# Official checker resource and submitted-source audit

The Wave105 official local dry run exited before its proposed reduction was
checked: the exact staged merged ancestor
`OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2`
had Lean exit 137 (SIGKILL). The copyright notice in that log was a warning,
not the end-of-build reason. No OOM counter was exposed, so memory pressure is
a plausible cause, not a confirmed kernel diagnosis.

For a new manual run, use a Linux/WSL host with at least roughly 16 GiB free
memory at start (prefer 24–32 GiB host allocation and ordinary backup swap);
this is a recommended starting point, not a measured minimum. Verify the
Wave104/105 staged source and tool hashes and use the catalogue's exact
FormalConjectures commit and Mathlib cache. After the official staging phase
has produced the exact source in the checkout, prebuild the existing merged
ancestor with
`lake build OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2`.
Then rerun the official unmodified `tools/check.sh` against the same source
and checkout. Do not substitute a manual .olean, trim the ancestry, or alter
checker limits. The Wave100 draft remains a reduction with four open children;
its success would not be a proof of H3.

The research a=6 third-gap theorem is checked; it is not a legal standalone
submission as archived. Its raw Lean import closure is about 881 kB versus the
default 524,288-byte individual file cap. The four natural width blocks have
raw closures of 268,529 bytes (b=6..18), 172,912 (b=19..27,29,30),
456,344 (b=28 or 31..44), and 462,123 (b≥45). These are sizing estimates, not
standalone files, lint passes, or resource receipts. A legal path needs an
accepted child reduction admitting exactly these restrictions, flattening
permitted proof declarations under its required official import, and the
ordinary lint, exact-theorem and axiom checks. No upstream change was made.
