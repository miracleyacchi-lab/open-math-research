M: Symmetric.grid produces GridSpan 4 b (b+2m+2) (2b+2m) when m>0,
m≤2n and b=(m+2)n+t for 0≤t≤m. Symmetric.even_rank returns the exact
expected-rank grid on 4≤b, m>0, b%(m+2)≤m and (2m)(2m+4)<2b+2m+4.
M: Both honest deformation directions use one parameter and simultaneous
nonvanishing, with no free local-rank premise at the grid conclusion.
O: This packet alone omits remainder m+1, noncritical 2b+2m, and odd
gaps. It does not discharge firstAxes, the full PaperInputs, or H3.

C: Every source in ORDER compiled under Lean 4.33.1 with warnings treated as errors, and the displayed axiom sets are standard. Independent Lean kernel replay against imports: pending. Wall times include any wait for the shared memory guard.
O: This is not a fresh replay of all upstream modules, or a complete proof of H3.
