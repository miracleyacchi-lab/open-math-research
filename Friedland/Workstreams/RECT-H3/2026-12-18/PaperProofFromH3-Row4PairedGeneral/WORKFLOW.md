# Lean workflow for the rectangular H3 proof

Work backward from the official theorem. Write only the missing
dependencies, reusing the fixed mathematical proofs and verified
Lean modules. Do not formalize unused alternative routes.

Write a coherent reusable proof block first. Typecheck its defining
interfaces and its connection to the actual physical configuration
early so it is safe to build on. Then continue writing dependent work
while independent kernel verification of fixed revisions proceeds
in parallel. Do not gate all implementation on every previous
independent replay. Use subagents for non-overlapping dependencies and
review; shared-memory builds stay within the existing resource guard.
GitHub verification must be tied to a fixed commit.

Keep draft code, strict Lean checks, independent kernel passes, and
computational diagnostics explicitly distinct. An asserted rank,
finite arithmetic check, or unused coordinate specialization is not
an actual GridSpan result. Run the full independent checks and the
official checker before claiming submission readiness.
