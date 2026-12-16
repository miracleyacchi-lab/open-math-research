# Contact-density construction with no table or axis bounds

Build WidePureTail31 after WideMatrixTail30, then WideContact31
(after WideDensity29 and MidSpareCritical). Lean 4.33.1,
-j1 -DwarningAsError=true. WidePureTail31.log is the successful first
module of an earlier two-module run, extracted through the checked
marker. The second module was fixed and separately recompiled in full
as recorded by WideContact31.log. Both axiom audits use only standard axioms.

RectangularH3.Wide29.pure_tail supplies NatRealized a q c 0 0 y p for
q∈{2,3}, D+p=qa, D,p>q, p mod q ≠ 0, Dc≤qy. A live coupled 3×3×2
chart covers the mod-3 obstruction where splitting into two individual
coordinates would have wasted an arm. A matrix_frame of pm genuine marks
is extended by this tail, then repeated across the width using actual
common-open gluing. All input tests in contact_grid are arithmetic.

RectangularH3.Wide29.universal_contact proves SpanAt for Strict, q∈{2,3},
D+p=qa, D,p>q, p mod q ≠0, Dm=qm+(a−2), b=qmn, R=pmn.
In particular contact_small_deficit needs only Strict, q∈{2,3},
q(a−2) ∣ b and qE=(q+1)b. These two deficit ratios apply at unbounded
first, second and third axes, but they are not the whole smallDeficit field.
