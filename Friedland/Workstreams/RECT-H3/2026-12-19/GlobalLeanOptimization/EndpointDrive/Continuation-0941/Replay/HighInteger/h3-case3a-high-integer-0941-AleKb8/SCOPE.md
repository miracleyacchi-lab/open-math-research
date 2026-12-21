# Case 3a high integer subset (not the whole high case)
Base Git commit: 7d2255bbc82ecc4853700cc51072b3ee53edcdd3.
The input root `official_after_a17_second_and_case3a_low_integer_0925` is pinned
by the official low source blob fb08f7c26b87f6cc9223e27125feb2702a440197.

On the high guard 13≤a, L+10≤E, 2E≤3b, set d=E−L. Then d≥3,
E=L+d, and 2d≤L, so the prior accepted AxisGraph.strict_remainder
applies precisely with the additional slack hypothesis
(R−c)(L mod d)≤RL−Ec. This proof imports no alternative complex
algebraic-closure proof and excludes neither the rest of the high case
nor any unsupported low case.

New verified witness (a,b,c;R)=(13,44,421;506): L=55, E=66,
d=11, 2E=3b=132, L mod d=0, RL−Ec=44, R(c+1)=507.
The same theorem contains Strict, old Scope, old Cap and actual GridSpan.

Strict 3.570 s (3,362,784 KiB); independent 3.727 s (2,922,412 KiB).
Shared lock wait 28 s; only propext, Classical.choice and Quot.sound.
Only this new module was compiled; original geometry was not replayed.
The failed first attempt is separate and outside the accepted hash set.
