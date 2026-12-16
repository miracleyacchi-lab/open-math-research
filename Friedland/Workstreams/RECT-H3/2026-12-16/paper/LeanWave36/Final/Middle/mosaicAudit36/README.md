# Avoiding double-counting the old directed gate

For a row of the 522-interval sample satisfying fresh, new_terminal
proves that its right endpoint was not accepted by Legacy even
with the whole plateau lift, that the new check accepts it, and that
each member of the recorded interval has the actual grid witness.
The bounded-menu check is by kernel reduction. #eval counts are
computational only. This measures terminals, not uniqueness of proof
of every interior point relative to all other methods. Depends on
Early35Run and Early34TicketRoster.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36Audit.olean Early36Audit.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
