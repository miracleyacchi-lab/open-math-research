# Exact two-part split obstruction from a modular inverse

Take any naturals with R m=c h+1, 0<m<c, and RL=Ec+s. The
theorem Middle36.Farey.allocation_iff states that a split into two
positive widths t,c−t and integer owner counts r,R−r satisfying
E t≤r L and E(c−t)≤(R−r)L exists if and only if L≤s m. It gives
the actual budget witness t=m,r=h when the inequality holds.

For necessity take the lower-density side. Then v=R t−c r and
m v is congruent to t modulo c. Because 0<t<c, t≤m v and v>0.
The cost bound yields L v≤s t, hence L≤s m. No finite search,
dimension cutoff or primality assumption is involved. This is a
criterion for integer budget feasibility, not for actual tangent rank.
The only direct module import is Mathlib.Tactic.Ring.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36Farey.olean Early36Farey.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
