SIX_GATES §2.2, elementary mixed branch: when k≤min(n,n') and a disjoint
source-label pool has at least l labels, choose l distinct labels and one
third-coordinate basis for them. For every chosen label, the selected k
literal regular coefficient rows are independent. Their k-square middle
minor is a nonzero polynomial in one common original-middle matrix Y.
Their product is nonzero over the infinite field, so all the minors are
nonzero at a single Y (the already checked shared_physical_minors92).
The chosen full middle factors therefore give the whole k*l tensor block.
The per-owner coefficient vectors are assumed realized in the common
original source coefficient space. This is not the higher-width mixed case.

CUBEROOT §2, unresolved formalization: with v=t the derivative row of fixed
index is the same projected w_k Y at every label, before tensoring by
the varying z_i. The derivative span is contained in span(w_k Y) ⊗ H, so
its dimension is ≤d*l; adding at most p ordinary rows gives rank ≤d*l+p.
This is strictly less than p(d+1) when p>l and d>0, so the specialization
cannot discharge the full-row-rank case. The paper uses v=t^4−t with
diagonal 4t_i^3−1; in its interpolation basis the actual marker middle row
is (t_i^3−1)c_a+t_i²c_(a−1)+t_i c_(a−2)+c_(a−3), not a fixed w_k Y.
The interpolation-coefficient formula, run/shift degeneration, and
translation back to the shared physical incidence remain separate tasks.
