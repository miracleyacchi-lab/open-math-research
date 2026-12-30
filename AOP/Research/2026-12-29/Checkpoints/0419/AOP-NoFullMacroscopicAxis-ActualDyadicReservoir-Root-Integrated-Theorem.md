# No full macroscopic actual factor: exact dyadic reservoir synthesis

Independent root elementary consequence of the already audited actual B-ary reservoir all-width criterion (checkpoint0341, AOP-Reservoir-Bary-ToricHadamard-LogBaseExplicit-AllWidth-Addendum.md). All shapes with full total projective dimension T→∞ and largest actual projective factor A=max_i(a_i−1)=o(T) admit the reservoir eventually. The result gives exact all-rank classification along these sequences, with no arbitrary factor fusion.

Choose a largest actual factor d as last. In the remaining actual base S=T−(d−1)~T, maximum A_base≤A=o(S). The B-ary criterion for an actual subset I of base axes uses
E_R(I)=Σ_(i∈I)(a_i−1)/max_(i∈I)(a_i−1), B=min_(i∈I)a_i.
It holds if E_R≥C_B(1+ceil(log_B S)+8), with C_B≤80 (40 for B=2 or B≥16), and then all actual appended widths and ranks are classified. Use exact prior physical theorem, no new abstract normals.

Partition base projective sizes a_i−1 into dyadic bins [2^j,2^(j+1)), j≥0. For every nonempty bin I_j with n_j members, E_R≥n_j/2 and B≥2^j+1. Suppose no bin satisfies criterion. Then every n_j<160(9+ceil(log_(2^j+1) S))≤160(10+log₂S). For bins with 2^j≥sqrt(S), log_(2^j+1)S≤2, so n_j<1760 independently of S. Summing their weights a_i−1<2^(j+1) by the geometric series up to 2^j≤A_base gives total <7040 A_base=o(S). All bins with 2^j<sqrt(S) have total <640 sqrt(S)(10+log₂S)=o(S) by the same geometric series (a boundary bin is included on this side). Thus the sum of all base projective sizes is o(S), contradiction to it equaling S. Therefore some genuine actual bin satisfies the reservoir criterion along every sequence with A=o(T), for all sufficiently large T.

This proves the audited reservoir's balanced expected ranks and exact unbalanced defect law for this whole no-macro asymptotic regime. In fact the last d=o(T), while N grows enough by the reservoir condition, so balanced eventual, but no extra dimension assertion is needed: the prior theorem already classifies every width. This is not a numeric finite threshold, nor arbitrary patterns with one/two actual macros. No Lean verification or full AOP claim.

## Stronger direct scope
The bin counting actually assumes only that the chosen actual base after removing any last axis has S→∞ and max base size A_base=o(S), not that the full shape has no macro. It covers a single full macroscopic last axis of size comparable to the sum of all other axes, if each other actual axis is individually o(S), as well as any much larger last axis with that same base property. The reservoir criterion is independent of appended width. Do not assume A_base=o(S) when the sole full macro dominates the total and the second axis is a macro of the much smaller base.
