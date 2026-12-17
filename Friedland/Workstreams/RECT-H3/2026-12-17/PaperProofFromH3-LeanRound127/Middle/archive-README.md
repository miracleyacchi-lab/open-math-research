# Three exact middle fields discharged together

**Verified reduction, not a completed H3 proof.** In the original
`RectangularH3` namespace, the theorem
`official_iff_without_narrow_middle28 : H3Exact ↔ PaperWithoutNarrowMiddle28`
takes no extra premises. Its right side is still a proposition requiring
proof. At no point is an upper endpoint identity equated with the geometric
span assertion.

The direct imports are `MiddleResidualBridge28`, `NarrowFinal28`, and
`U35Final`. The first composes the lower assembly with two explicit upper
slots. The terminal fills both slots with their actual proof terms. Thus
the original `PaperInputs` requirements `smallLower` (26,430),
`smallUpper34` (25,726), and `smallUpper35` (77,642) no longer need to be
supplied by the caller. Their disjoint union has 129,798 strict formats.
They do **not** cover every format with 13 ≤ a ≤ 24 and b ≤ 64:
the early strip and the small-deficit tail are separate.

The ten remaining fields in this exact interface, in declaration order,
are `firstAxes`, `largeFirst`, `smallWide`, `early`, `smallDeficit`,
`outer`, `braid`, `projective`, `centered`, and `upper47`. These are not
ten disjoint regions or a numerical estimate of work remaining. The
original grid bound, ceiling and witness-before-target quantifiers are
unchanged. There is no claim of an official Left to Solve run.

## Reproduction

Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. On the research project
source and .olean search path used for the Wave 27–28 terminals (including
the original directory of `U35Endpoint`, not just `U35Final`), use a clean
directory for this one file and run:

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
    lean -j1 -M4600 -DwarningAsError=true -o MiddleFinal28.olean MiddleFinal28.lean
    leanchecker -v MiddleFinal28

The first log records elaboration and the standard axiom set only:
`propext`, `Classical.choice`, `Quot.sound`. The second log records a
separate kernel replay of the **terminal module against its imports**;
it is neither a fresh replay of every upstream project constant nor an
independent verification of the Lean kernel. The two INTERFACE manifests
bind all three input terminals, interface adapters and foundational modules
to the observed files. Their object hashes identify this build; paths or
different builds can alter .olean hashes.
