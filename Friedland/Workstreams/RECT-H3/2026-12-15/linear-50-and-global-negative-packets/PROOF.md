# RECT-H3: long radial selections and wider negative budgets

Target: [strict rectangular H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3). Write `L=a+b-2`, `R=ceil(abc/(L+c))`, `E=ab-R`.

- [LONG_RADIAL](LONG_RADIAL.md) eliminates the small-deficit branch E<2L for a≥1000, ac≥200b^2. Its long-selection and sequential-incidence arguments do not assume k<a-1. Together with the earlier mixed-Hessian theorem for E≥2L, this removes the deficit condition. [NO_DIM_GATE](NO_DIM_GATE.md) eliminates the separate lower bound on a at ac≥300b^2.
- [LINEAR_50](LINEAR_50.md) lowers that long-axis coefficient to 50 for a≥1000, without a separate aspect or deficit gate. [ALL_C_UNIFIED](ALL_C_UNIFIED.md) proves every eligible c already at a≥6000(b/a)³.
- [WIDE_FREE](WIDE_FREE.md) permits up to s-20 exceptions per cluster for s≥60, with an explicit residue gate, and gives the whole negative interval when L≤(s-22)s(s-1). [TRANSITION_WIDE](TRANSITION_WIDE.md) combines it with G23 and records the larger odd-a short-axis range.
- [ZERO_GATE](ZERO_GATE.md) permits cluster demands smaller than one whole packet for s≥100, using an actual hierarchical cut into three ordinary pieces and a reserved pair, and raises the residue-free bound to L≤(s-21)s(s-1).
- [SHORT_AXIS](SHORT_AXIS.md) fills the intermediate finite band and, with the analytic tail, proves all c<L for a≥27 and b≤max(4a, floor(a²/4−6a)).
- [MIXED_PROJECTION](MIXED_PROJECTION.md) strengthens the necessary mixed-product test. [CLUSTER_BARRIER](CLUSTER_BARRIER.md) proves a necessary condition for a specified bounded disjoint-cluster method; [NONCLUSTERED_PATH_OPEN](NONCLUSTERED_PATH_OPEN.md) records the open rank step for going beyond that method.

The proofs invoke the earlier fixed radial and tangent-perturbation lemmas and end at the original integer-grid conclusion. The finite packet-base enumeration is part of a proved induction. The remaining samples and local finite-field tests are not general rank evidence. None of these statements solves the unrestricted target.
