# Earlier signed Hall positivity: t=10 through 15

30 December 2026 JST. Symbolic addendum (no Lean or finite matrix tests) to AOP-Arbitrary-MinAxis-Signed-Hall-Early-Long-Third-20261230.md, SHA256 041491c67266ed377a99703317a890472baf12d64189028af6f54c17449195b0. It lowers that theorem's start from t=16 to t=10, at the same a≥4000 and b≥a. Use the original proof for t≥16. In the narrower 10≤t≤15, only the argument for Z_g≥0 and the elementary statement d_i≥3 need replacement; its geometric and slot proofs apply unchanged whenever d_i≥1, and all the other numerical inequalities were for t≤20√b.

Keep μ=r/a, κ=b−μ, d_0=2 floor μ−b and write F=μ−floor μ∈[0,1), dbar=d_0+2F. The exact floor gives dbar>D*−2/a where D*=bt/(2L+t). Since t≥10,b≥a≥4000, dbar≥10b/(4b+6)−2/a>2.498. In particular d_0≥1, m≥b/2, d_i≥2, and all basic pivot and duration inequalities still hold. When t≥13 the same lower bound with t=13 gives dbar>3.24.

As in HALL_WINDOW §2 write u=M_g−μ, v=d_(g−1)−dbar. Balanced increments give u≤1−F, v≤1−frac(2F), and the exact expression is
  Z_g=μ dbar−(κ−1)v−e_g u+(σ_g−σ/a).
The last difference is strictly greater than −1, e_g≤b+15 and κ−1≤b/2. If d_0≥4, then μ dbar≥2b, while the two losses and rounding together are ≤1.5b+16; thus Z_g>0.

Suppose F≤1/2. At F=1/2, v=0 because the two-step count is exactly constant; at F<1/2 use v≤1−2F. In both cases
  Z_g > b(d_0/2+3F−3/2)−16.
When d_0=2, we have F>.249, sufficient. The possibility d_0=1 is excluded here by dbar>2.498. When d_0=3 and t≥13, F>.12, also sufficient. In the remaining d_0=3, t≤12, μ dbar≥(b/2+3/2)3=1.5b+4.5. If v≤0 the first loss is nonpositive and the remainder is at most b+16. If v>0, since d_(g−1) is an integer and dbar≥3, it is at least 4, so e_g=a−2+t−d_(g−1)≤b+6. Also κ−1≤b/2−2.5. The losses plus the strict rounding error are less than (b+6)+(b/2−2.5)+1=1.5b+4.5; again Z_g>0.

If F>1/2, both u≤1−F<.5 and v≤2−2F<1. For d_0≥2, μ dbar≥1.5b against total losses <b+8.5. For d_0=1, F>.749 by dbar>2.498, so the two losses total at most .251b+.251(b+15), while μ dbar>1.249b. Thus all demands are positive, completing the addendum. The transport uses H=8 for min d_i≤6 and H=2 for min d_i≥7, unchanged.

The same signed uniform Hall delivery cannot simply be pushed down to t=9. For infinitely many true formats take a=b even≥4000 and t=9. Here m=b/2+1 and F∈(0,1/8) by the exact floor, since the unfloored offset in μ above b/2 is 9b/[2(4b+5)] and the floor loss is less than 1/b. At any high owner g the predecessor is low since 2F<1. Thus u=1−F, v=1−2F, d_0=2, d_(g−1)=3, and e_g=b+4. Substitution yields
  Z_g=b(−1/2+3F)+2(1+F)^2+(2+F)(1−2F)−4(1−F)+(σ_g−σ/a).
The leading term is <−b/8 and the remaining terms are <3, hence Z_g<0. This is an actual signed **capacity obstruction to this uniform construction**, not an actual secant deficiency. Such a case calls for recovering ordinary dependencies as in FIRST_GAP, or a different count/receiver specialization, rather than reusing nonnegative-demand Hall.
