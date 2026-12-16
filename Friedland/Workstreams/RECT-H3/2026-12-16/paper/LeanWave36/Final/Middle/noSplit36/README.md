# A finite obstruction to separate-cost strategies, not to H3

The input list is the 56 retained short-wing triples plus the four
short-axis triples from the current 2+2 roster (literal values here).
For every listed triple, the theorem obstruction proves
* gcd(R,abc)=1; slack lies in [1,8];
* enlarging any one axis by a positive integer makes R too small
  even for the dimension budget;
* in any axis there is no nontrivial split into two widths with
  integer owners summing to R, each satisfying its own dimension
  budget and the relaxed one-slice test when applicable.

Explicitly, for a split of the last axis into t and c-t assign r and
R-r to the sides. A part (t,r) must satisfy (ab-R)t ≤ r(a+b-2), and
for t=1 the extra inequality is only (a-r)(b-r) ≤ R, using natural
subtraction. Even charging all R labels as matrix arms thus fails.
The obstruction concerns exactly this arithmetic model. It neither
rules out coupled differential transfers nor implies anything negative
about full tangent rank. All list checks here use decide +kernel.
Depends on Early33Trim18.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36Obstruction.olean Early36Obstruction.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
