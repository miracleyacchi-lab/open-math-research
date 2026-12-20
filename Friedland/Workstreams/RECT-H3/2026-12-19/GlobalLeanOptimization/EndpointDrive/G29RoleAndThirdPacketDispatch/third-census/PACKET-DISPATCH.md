# Third-gap finite negative callback: one shared uncharged packet geometry

For each arithmetic residual (a,b) after the Wing and the four fixed GridSpan extensions, c=a+b+1, R=expected a b c, M_i=⌊(i+1)R/a⌋−⌊iR/a⌋, K_g=b−M_g, e_g=c−M_g−M_prev, d_i=M_i+M_next−b, X_g=K_g e_g−R+M_g+M_prev (integer). The common numeric receipt is an allocation (A_{ig}\in\mathbb N):

1. If A_ig>0, g≠i,next and d_i+1≤A_ig.
2. For each i, ∑g A_ig=M_i.
3. For d_i∈{0,1,2}, define Q_jg=∑_{d_i=j} A_ig. For all g, 0<e_g, M_g≤b, M_g+M_prev≥b, 2j+1≤e_g and ∑j(j+1)⌈Q_jg/e_g⌉≤K_g.
4. For each g, X_g≤∑j j Q_jg.

The deterministic finite checker is separate from discovery: the old fill/verify edges can leave unused labels, so cannot directly instantiate a route equivalence. pad101.py augments each row to a partition of all labels, preserving the stronger cyclic capacity, with all 383 passed in C replay. It recomputes the row-sum, support, packet lower bounds, delivery, and cyclic capacity without assuming greedy optimality. A_ig has no charge. Even d=0 rows must assign every label; they contribute capacity but no delivery. Structural classification is on *original* uncharged packet sizes, not claims about arbitrary padding variants.

Lean readback: for every nonzero A_ig use splitThirdPacketNext (P=d_i+1). Packet size proof is [P,2P−1] and sum is A_ig. Packets are dependent triples (i,g,index); enumerate grouped by destination with prefix sums to construct addr to Σg Fin(Q_jg) and start; same offsets enumerated grouped by source give route into Σi:{i//d_i=j} Fin(M_i), both surjective via receipt equalities. Legal routing by positive A_ig edges. This supplies PurePlans98 for grid_of_canonical_pure_physical_plan101, with roster_of_count102 from the telescoping sum of M_i. The cyclic slot geometry in 101 (not ThirdSegmentGrid107's analytic margin sufficient subset) supplies actual physical columns. It does not need additional per-format kernel or Schur tests. Missing: generic dependent-Sigma address constructor and a captured, Lean-accepted numeric receipt; no new 383 GridSpan endpoints claimed.
