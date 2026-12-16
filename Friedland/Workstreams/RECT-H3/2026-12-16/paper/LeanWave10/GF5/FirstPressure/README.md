# Wave 10 first pressure format

The initial pressure format (4,11,25) now has a kernel-verified
`GridSpan 4 11 25 29`. The factored GF(5) solution uses 10 compiled
product and literal-geometry shards followed by assembly and grid lift.
`four_second_last_two` discharges every strict four-row case
with E=L+2 except (4,25,66) and (4,27,72). The exact modular arithmetic
inputs for the other formats were checked externally and their Lean
validation is not complete. In particular the true radial predicates
of both remaining formats, checked separately, do not on their
own prove that format.

To replay unpack the companion FirstPressure archive and check its
SHA256SUMS. Build the modules list with the checked GF(5) infrastructure
in LeanWave10/GF5 on the import path, then compile FourPressureReduced
and FourPressureFirst with the same memory cap. The final axiom audits
are in the accompanying logs.
