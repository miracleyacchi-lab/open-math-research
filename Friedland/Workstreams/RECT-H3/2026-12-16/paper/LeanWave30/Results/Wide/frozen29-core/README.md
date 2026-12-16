# Rational density at unbounded width: structural core

Lean 4.33.1, direct predecessors from the rectangular H3 research branch.
Build WideArithmetic29, WideFrames29, WideRecord29 (independent); then WideDensity29.
Direct external imports: SplitFin26, SplitLeaf26, NarrowLeaf28N3, NineSplitRoute25,
SplitGridBridge26, PlateauEndpoint, Mathlib.Tactic.Ring and Lean.Elab.Tactic.Omega. 
The .log files are compile/axiom logs. The .kernel.log files are separate replays
only where present. No assumption that H3 is already true enters the construction.

Theorem RectangularH3.Wide29.span_ratio requires Strict a b c, q>0, p<qa,
b=qn, expected a b c=pn, v≤b, a pure square NatRealized a q q 0 0 (qa−p) p,
and Record a q p v. It concludes SpanAt a b c. With D=qa−p, the record
requires m>0, q m(m−1)≤v and for t=m,m+1 and all residues h<q,
some w,y with w≡h mod q, Dw≤p(a+v−2), p(a+qt−2)+qy<Dw+q,
and a genuine Route a (qt) w (pt) 0 y 0. The latter is geometric input;
its derivation is required, not inferred from arithmetic. The complementary
C arms are supplied by actual owners on the opposite side in realized_nat_split.
The Frobenius decomposition of n glues these pieces at C=floor(p(a+b−2)/D),
and projection handles all smaller c. C itself need not satisfy Strict.

Theorems exact_half / exact_third require Strict, Record, v≤b and
qR=pb. They produce GridSpan at the expected rank, constructing the pure
squares internally for q=2 (odd p, min(p,D)≥3) and q=3 (3∤p,
min(p,D)≥4) respectively. The companion bands directory supplies the
finite records at v=65, 13≤a≤24, qa<2p, p+3q<qa and p mod q ≠ 0.
This core alone does not close smallWide or outer.
