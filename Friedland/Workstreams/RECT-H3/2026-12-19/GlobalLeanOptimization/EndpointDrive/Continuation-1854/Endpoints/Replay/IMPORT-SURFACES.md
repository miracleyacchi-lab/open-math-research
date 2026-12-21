# Exact active-root surface overlays

The parent remained the exact prior D7+A17+D9 root. This experiment did not
import the separate high-deficiency Valid. It did not remove any declaration
from the parent or use a different formulation of H3Exact, Ends, or afterHit.

- Coverage: exactly the old source with line 1 changed from import Lean
  to import Lean.Elab.Tactic.Omega. Body SHA-256 unchanged:
  0592685e3551a1a939922c878b9de042b0b06c1783efc84b83cd245807d0354a.
- ThirdFiniteOverlapRecovered: exactly the old source with line 1 changed
  from import Lean to import Lean.Elab.Tactic.Decide. Historical tables,
  definitions and existing decide +kernel proofs unchanged. Body SHA-256:
  68f399b853395853bb526733de98b74e213ac5eb39093069a30b6c6a8826ce8f.

Both replacements use the original module name only in a fresh higher-priority
overlay. The canonically pinned originals are untouched. Use the two
objects together, not a mixture. Ordinary strict Lean and independent
leanchecker verify each reconstructed leaf and the actual new consumer.
The original chronological result remains valid with its original imports.
The new candidate uses the same H3Exact and Valid transport.

Source-backed census resolves all 5,826 prior union headers. The only
parents of the umbrella Lean are these two modules. Removing just one
does not shrink the graph. Replacing both drops the otherwise unnecessary
compiler/front-end/Std imports (static approximation ~848 headers /
74,402,376 object bytes before any measured check). Static byte counts are
not a RAM test. Mathlib.Tactic is already absent from the proof-light HIGHER
graph; do not repeat its completed earlier work.

The previous actual-root union, before either surface overlay, failed
under ordinary strict Lean at interpreter memory 3,489,280 KiB after
5.265 seconds. It was not repeated unchanged. The standalone HIGHER
physical hit is already separately verified and is not rechecked as a
new mathematical proof by this experiment.
