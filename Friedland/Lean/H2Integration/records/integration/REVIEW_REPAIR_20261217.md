# Square H2 review collision repair — 2026-12-17 JST

Prior run: https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49939793405
Artifact 17065361208; SHA256 e9b25f6f749a6e0ebbd96a94526f324637dec8d6ef3e9bbeb35b5d278b507e7f.

61/61 cases, 15,030 prerequisites and SquareAssembly previously passed.
The failing ReviewSquare used an already-imported OMA.solution (the
JoinedCoverage generator retains that name for a different target).
BothReductions.lean's guard accepts an exact absolute theorem identifier;
it kernel-checks the expected type independently of elaboration.
This repair changes only the three occurrences of that identifier in the
failed ReviewSquare, retaining the exact imported target and proof term.
The old proof, original source manifest, checker, and all accepted sources
and objects are unchanged. A local artifact preflight authenticated all
15,031 prior proof records and generated the revised source
SHA256 cf9c2ef1cc5e043c8dceeecece02f3835c562752a8650b62ba4ad50efe16c1a2.
The new one-shot workflow re-audits the immutable archive selection,
checks the actual selected object bytes, and uses a flat hard-linked view
without regenerating or recompiling any accepted Lean module. It
compiles, audits and kernel-replays only ReviewSquare under the existing
9 GiB cap. It refuses to report acceptance without all three successful
checks and the original statement guard. The local preflight is NOT a
new Lean verdict. The research review is NOT an official submission:
the official proof file still requires a clean OMA.solution context and
the prescribed submission checks. No recurring research is restarted.
