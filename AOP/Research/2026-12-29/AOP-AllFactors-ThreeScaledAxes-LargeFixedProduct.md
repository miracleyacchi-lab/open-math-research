# Exactly three scaled axes with sufficiently large fixed-axis product

Status: elementary new corollary of the independently accepted no-width double-occupancy actual tangent theorem (0297) and independent partition irreducibility replacement (0300). No new joint subspace assumption. Independent review requested for asymptotic inequalities. Covers three scaled axes (not previously guaranteed by ≥4 scaled-axis corollary), with explicit fixed-factor product condition. Not all fixed small products or unrestricted AOP.

Fix any finite list of constant vector dimensions ≥2 with product C, and three positive rational ratios u,v,δ. Reorder the three ratios so δ≥max(u,v), let n run through admissible integers making unscaled ratios times n integral. Consider genuine format
(constant factors, un, vn, δn).
If
C u v > 2(u+v)(u+v+δ),                                          (1)
then for every sufficiently large n ALL secant ranks have expected dimension. The threshold is uniform over all residues, both critical ranks. For equal ratios, C>12 suffices, for instance four fixed binary factors (C=16) and three arbitrary equal growing axes. This uses only established BC far rank and true double-occupancy transfer, not unproved three-factor critical rank. If fixed list empty, (1) impossible; so base has at least three factors as required.

## Proof

Choose last d=δ n, base factors constants and un,vn. Put A0=u+v, P=u v; then N=C P n², S=A0 n+O(1), last d=δ n. At either integer critical r=floor/ceil(N d/(S+d)), set p=A=r, k=floor(r/d), H=r−kd. Then
p/N → λ=δ/(A0+δ)∈(0,1),
k/n → K=C P/(A0+δ)>2 A0 by (1).
Therefore eventually k≥2S, p<N, k≥2S−σ−1 for every middle 1≤σ<S, and all actual penultimate high/low room conditions hold:
N−(k+2)S−(2k+2) = [C P−K A0] n²+O(n) = C P λ n²+O(n)>0.
Here O(1) or O(n) constants fixed by chosen ratios and fixed dimensions, unchanged by either floor/ceil critical rounding.

Actual base k+2 affine tangents independent by BC arXiv:2312.12335v2 Cor.3.5, since
N/(S+1)−(k+2) = [C P/A0−K] n+O(1) = (K δ/A0)n+O(1).
δ≥A0/2 implies K δ/A0>A0 by K>2A0, so eventually gap≥S+1. The actual k and k+1 tangents also independent. Thus all source no-width double-occupancy gates except irreducibility premise hold. We now verify the stronger tangent partition premise (P) from 0300; raw p>B not needed.

For any nontrivial base partition, order product dims α≤β, N=αβ. Let t=max(0,k−α+1), z=max(0,p−α+1). Need τ_J(t)+z−t≥β, where τ_J(t) true generic affine tangent rank in larger side J (β). If each side contains a scaled axis (one each), α,β=Θ(n) (all constants fixed) while p=Θ(n²), so eventually z≥β; actual rank≥t up to β, and if t>β then τ_J(t)=β, with z≥t because p≥k. Either way partition holds (or use z≥β directly as pure span).

Otherwise smaller side entirely constant eventually, α≥2 fixed; J contains both un and vn and maybe additional constants, β=N/α, largest axis A_J≥max(u,v)n. Then t=K n+O(1), z=λN+O(n), and z−t=λN+O(n) using p=λ N+O(n). A genuine coordinate ruling lower bound (already proved in partition source) gives
τ_J(t) ≥ min(β,t A_J).
As n→∞, normalized by N:
liminf (τ_J(t)+z−t)/N ≥ min(1/α, max(u,v)/(A0+δ)) + λ.
This exceeds 1/α strictly: if min chooses 1/α, λ>0; otherwise it equals (max(u,v)+δ)/(A0+δ)>1/2≥1/α because max(u,v)≥A0/2 and δ>0. No BC full-rank premise on a 2-growing-axis subproduct needed, even if that subproduct has a defect near critical. Thus (P) holds for sufficiently large n. Finitely many fixed partitions, both critical ranks, all simultaneously.

By independent accepted 0300 partition theorem every true generic low-coker nonzero f irreducible in middle σ. Independently accepted actual no-width double occupancy applies because all other gates above. If q=N−p outside strict kS<q<(k+1)S, actual k/k+1 grouping sign-compatible and genuine base tangent independence gives full expected rank (same source). Therefore both critical ranks expected, subsets/extension prove every secant rank. There is no reliance on unproved irreducibility outside the actual partition condition.

This improves ≥4 scaled axes asymptotic result in a genuine direction. It says nothing about C≤12 equal case or only 2 scaled axes; low k threshold remains a mathematical obstacle to this method, not a rank defect. In very unequal growing ratios, condition (1) adapts explicitly and may fail. The Fourier-moment criterion is a separate exploratory route for highly skew intermediate cases.
