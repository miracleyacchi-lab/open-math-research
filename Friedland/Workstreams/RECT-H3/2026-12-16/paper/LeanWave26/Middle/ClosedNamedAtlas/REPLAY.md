# Wave26: open path transfer with saturated and star endpoints

The two pointers now have independent fixed-point semantics. A donor
with a non-fixed forward pointer supplies collapsed cross rows to its
full destination and sends residual rows via the genuine centre-fibre
pivot. A self-pointing donor uses the real singleton star pivot; its
rows need not be delivered to a full destination. At a receiver the
backward pointer identifies a genuine full incoming block or marks
the empty block. The former checks both its forward edge and its
saturation inequality. In the latter case q = 0 so a hypothetical
full block is never used. All owners and colours are simultaneously
realized on one shared layout. Thus a path can start at an unsaturated
receiver and terminate at a star donor, rather than being forced into
a directed cycle. The number of credited rows in every active support
is bounded by the common occupancy check at its actual third slot.

Path.grid is a general implication for any passing arithmetic data.
Path.close25c handles the 12 remaining keys without any further
assumptions. Path.prior_covered uses the earlier equivalence to get
the 200-element Wave20 roster. These finite witnesses are not an
assertion about the rest of H3 or an LTS checker result.

For (23,23,51), the four path heads have 15 labels each and the
four star endpoints have 11 each; fifteen 12-label owners form a
cycle. The rank is 284 and the global slack is just 1. No parity
or generic-position assumption is added.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
On LEAN_PATH include Wave25C, Wave25A/B and all preceding modules.
Compile each module in ORDER by
    lean -j1 -M3500 -DwarningAsError=true --root=. -o NAME.olean NAME.lean
Data modules used the smaller -M1530. Compiler exit and axioms
receipts are included. For separate checks: leanchecker -v NAME.
The generator does not enter the Lean trust base. To reproduce in a
scratch copy: python3 emit.py plans26.jsonl ; python3 finish.py plans26.jsonl
with the successful data logs and olean files present. The optional
untrusted C++17 solvers path.cpp and last.cpp produced the saved plans;
the second is specific to (23,23,51).
