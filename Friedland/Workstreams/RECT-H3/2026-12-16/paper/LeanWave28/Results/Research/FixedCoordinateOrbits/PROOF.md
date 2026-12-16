# Fixed-coordinate orbit witnesses, M/C only

The full critical label count may be (R=nK+f). Use (n) free
(K)-orbits and (f=1) or (2) additional coordinate rank-one points
with pairwise distinct indices on every axis. A fixed coordinate point
contributes exactly its three coordinate crosses (basis tensors that
match at least two anchor indices). These crosses have disjoint
coordinate supports for two distinct anchors. They are never an
abstract row allowance. Each cross is invariant under diagonal
weighting and can be filled by actual velocity variables at that
fixed label.

Remove those cross coordinates from the ambient basis and project to
each character of the resulting complementary coordinate subspace.
Full row rank of the true free-orbit projected matrix at each
character suffices. As in the accompanying MixedRadixOrbits packet,
a full minor for each independently chosen prime-field tuple implies
nonvanishing of all minors together at one complex tuple; then Fourier
projection captures the quotient tangent directions. The remaining
cross coordinates are filled using the fixed labels. The group can
fix the anchors only projectively, which suffices for tangent-space
invariance. No root of unity is required in the prime field used to
prove nonvanishing of the minors.

The search uses exact multiplicity identities for the remaining
coordinate counts. In particular, if (X,Y,Z) denote cyclic weight
histograms and ((alpha_i,eta_i,gamma_i)) are the anchor weights,
the residual histogram is
(X*Y*Z-sum_i(T_{eta_i+gamma_i}X+T_{alpha_i+gamma_i}Y+
T_{alpha_i+eta_i}Z-2e_{alpha_i+eta_i+gamma_i})).
An FFT is only a candidate generator for integer (Z); solutions are
checked again with integer arithmetic and explicit complement
enumeration. Neither a capacity check nor an FFT output is counted as
a rank certificate. The following tests actually reach full rank in
all remaining buckets, using exact modular elimination:

| Format | Orbit order | Free orbits | Fixed labels | Field |
|---|---:|---:|---:|---:|
| 12×30×37 | 43 | 4 | 1 | 5 |
| 12×62×65 | 32 | 11 | 1 | 97 |
| 12×139×141 | 162 | 5 | 1 | 163 |
| 10×154×155 | 94 | 8 | 1 | 283 |

These are specifically separate from kernel-checked endpoint
certificates. They do not yet shorten the Lean roster.
