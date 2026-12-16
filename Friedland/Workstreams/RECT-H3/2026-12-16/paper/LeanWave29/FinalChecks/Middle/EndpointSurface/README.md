# Two one-parameter lists at a fixed pair

`RectangularH3.Middle29.two_strips` assumes **13 ≤ a** and
**Interior a b**. It proves that GridSpan at the literal expected rank
for every strict c is equivalent to ShortEnds a b and DeficitEnds a b
together. Interior means a checked grid witness for each strict c
with L+5 ≤ c and either c+6 ≤ 2L or 3b < E. It is a hypothesis of
this module, not an axiom. The separate MiddleEndpoint29 assembly is
required to discharge it from the three established fields under
13 ≤ a ≤ 24, a ≤ b ≤ 64.

ShortEnds asks only about c from b+1 to L+4, after the simple and
three-orientation even-pencil gates. DeficitEnds is indexed by
L+3 ≤ d ≤ 3b. For each d it requests a witness only at

    t = min((a-1)(b-1)-1, floor((ab-d)L/d))

with Strict a b t, 2L ≤ t+5, exact rank ab−d, and both gates excluded.
There is no assumption of an endpoint witness when the rank plateau
is empty. Theorem upper_of_endpoints uses the previously verified
projection at equal rank. Theorem through_two supplies the d ≤ L+2
case by existing nodal and even/odd constructions without importing
the four-row pressure certificates.

The Python script is separate bookkeeping restricted to the Wing
range of (a,b). Its output is *not* a Lean certificate. It counts
9,073 short keys and 32,143 deficit keys after only the stated gates,
not after every result in other branches. These 41,216 keys should
not be interpreted as 41,216 globally unresolved instances.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
With the direct imports and their compiled dependencies on LEAN_PATH:

    sha256sum -c SHA256SUMS
    lean -j1 -M4600 -DwarningAsError=true -o MiddleSurface29.olean MiddleSurface29.lean
    python3 check_strip.py

The log records elaboration and the standard axiom set, not a fresh
full dependency or official replay.
