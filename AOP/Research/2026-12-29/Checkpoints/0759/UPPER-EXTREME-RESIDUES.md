# Upper critical rank for two extreme width residues

This supplements the divisible-gap construction. Assume k≥2, b≥k, \(c=b+k\), and \(b\bmod k\in\{0,1,k-1\}\). Then \(\sigma_{2b+k-1}\) fills the ambient space on format (2,2,b,c). In particular, if \(k^2-1<2b+k+1\), the generic border rank is precisely \(2b+k-1\). For k=3 this proves the upper bound for every b≥3, and gives the generic border rank for every b≥3. This does not by itself prove independence at the lower adjacent rank.

Use the upper specialization in PROOF.md, with k groups, T_l=0, d_G=g_G for G<k and d_k=0, and y=k−1 stars with \(h_{*l}=g_l\). Now take \(b=kn+m\), group sizes n+1 for G=1,…,m and n for the other groups, \(m\in\{0,1,k-1\}\). Choose \(v_l(G)=G^{l-1}\) for l=1,…,k−1 (Vandermonde, with no entry zero) instead of group differences. The right block is full by the same argument with no equal-size requirement. The star radial rows on the central left conormal, after division by the common nonzero factor −ε, are
\[
  \sum_G v_l(G) S_G(g_l)=0,\qquad S_G=\sum_{i\in G}\beta_i .
\tag{a}
\]
These rescaled constraints no longer depend on ε, so they may be used with the limiting ordinary derivative rows at ε=0. As in PROOF.md, for each ordinary target j invert the group deletion matrix in the first derivative. For each ordered source/target pair G≠J, we obtain the partial-fraction constraints
\[
  \sum_{i\in G}\frac{\beta_i(d_J-d_G)}{t_i-t_j}=0 \quad (j\in J).
\tag{b}
\]
If \(|G|\le |J|\), the numerator has degree at most \(|G|-1\) and at least \(|G|\) roots, so all the associated residues vanish. If \(|G|=|J|+1\), vanishing at J makes the numerator a scalar multiple of \(\prod_{j\in J}(z-t_j)\); the leading coefficient is the sum \(S_G(d_J-d_G)\) (using denominators z−t_i, which only changes an overall sign in (b)). Thus all the residues vanish when that sum vanishes.

In particular β_i is zero on each small source group (all its directional components vanish). For m=0 all groups behave this way. For m=1 only \(S_1\) remains, and the k−1 equations (a) say \(v_l(1)S_1(g_l)=0\), forcing \(S_1=0\). For m=k−1, the distinction larger→larger yields \(S_G(g_J-g_G)=0\) for each pair of large groups, so \(S_G\) takes the same value \(\theta_G\) on all basis directions g_l. The equations (a) now read \(\sum_{G=1}^{k-1}v_l(G)\theta_G=0\) for all l. The restricted Vandermonde matrix is invertible, forcing \(\theta_G=0\). In all cases the appropriate sums \(S_G\) vanish; the preceding polynomial argument then forces every directional component and every β_i to vanish. Therefore the limiting matrix of derivative rows augmented by the rescaled radial rows has full column rank. This persists at nonzero sufficiently small rational ε, where the rescaled radial conditions are equivalent to the actual conditions. The first-order lifting lemma from PROOF.md completes the construction. Proof is mathematical, not a Lean check. The interiors \(2\le b\bmod k\le k-2\) and lower rank without the established divisibility hypothesis are not claimed.
