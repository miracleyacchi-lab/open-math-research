# Genuine adjacent rational-residue intervals and an asymptotic density corollary

30 December 2026 JST. Conditional here only on the new generalized higher-residue proof AOP-Arbitrary-Normal-Residue-Grouped-Multiplicity-Gale-Coupling-And-Rational-Rank-Families-20261230.md SHA256 bed8abfe18d47982197804f6558830e473d077289b971914947a2680bd0d2d8b and its actual Hadamard source; independent review pending. This records exact arithmetic to obtain adjacent critical ranks beyond the residue-small range, not a full AOP assertion.

Let the core consist of D binary axes, N=2^D. For any fixed integer t≥0 and real δ with 0<δ<1/2, take integer s satisfying δ D≤s≤(1−δ)D and F=tD+s>0. Set g=gcd(D,s)=gcd(D,F). We verify the generalized grouped proof when D is sufficiently large depending on t,δ and
  g ≥ C := ceil(8(t+1)(t+2)/δ).
Use two genuine binary grouped cores A and B of projective dimensions s and D−s. Their residues f_A=(t+1)s and f_B=t(D−s) (possibly zero) sum to F. Both groups' true local weighted ranks come from the integer-residue lemma; their genuine ordinary rank t+2 and t+1 independent tangents exist at coordinate words with bit-triplet distance ≥3 once sizes are large. The genuine local mixing uses at most k_*=(D+F)/g≤(t+2)D/g selected labels. All radial capacities r_j=2^(d_j)−d_j−f_j are eventually much larger than k_*+1 (d_j≥δ D, and t fixed). In each potential source with residue f_j>0 choose P=floor(d_j/2)+1 tropical layers, valid for d_j large. Its good moment starts satisfy
  (P−1)d_j−f_j−(P−1)^2 = floor(d_j²/4)−f_j ≥ d_j²/8
for d_j sufficiently large, since f_j≤(t+1)d_j. Also
  k_* f_j ≤ ((t+2)D/g) (t+1)d_j ≤ (t+1)(t+2)d_j²/(δg) ≤ d_j²/8.
Hence every possible source at all rounded local k has the exact required stacked Hadamard rank supply. The general theorem proves the genuine appended rank at r=N−D−F for any last width c. No binary-width search is necessary.

## Exact critical intervals from adjacent supported residues

If both F and F+1 meet that guard (in particular s,s+1 in the stated range and both gcds≥C), then write r=N−D−F. The actual ranks r and r−1 both have expected tangent dimension for ANY appended c, so in the integer range
  ceil(D(r−1)/(N−r+1)) ≤ c ≤ floor(D r/(N−r))
they are the true floor/ceil of Nc/(D+c), with possible perfect endpoints. Adding/deleting actual marks gives every expected secant rank in that entire c interval. Its unrounded length is exactly
  D N/[(N−r)(N−r+1)] = D N/[(D+F)(D+F+1)],
which is comparable to N/D for fixed t,δ; the intervals are nonempty for large D.

A simpler concrete t=1 subset uses D/3≤s≤2D/3, g≥128, s≥24. Only the f_A=2s group can be surplus since the B ratio E_B/f_B=2 and every rounded local k≤2q. With P=floor(s/2)+1 in A, the good count floor(s²/4)−2s≥2s(2D+s)/g follows from 2D+s≤7s and (1/4−14/128)s²−2s−1≥0 at s≥24. For such D also D−s is large enough for the literal ordinary rank two in B; A ordinary rank three follows from distance-three binary words. Choose D a multiple of 16512=128·129 and s≡128 mod16512. Then s divisible by 128 and s+1 divisible by 129; if both lie in the stated range their two gcd guards hold. For D≥3·16512 such s exist in that interval, and each produces an entire genuine c interval with all secant ranks. The normalized scales are near c/N≈1/(2+s/D), not merely near the unbalanced endpoint.

## Asymptotic density in any fixed positive normalized width band of this type

Let D tend to infinity through positive multiples of the product of primes up to a bound B→∞ (for example take D equal to that product, ignoring finitely many initial cases). For fixed C, the proportion over all residues s mod D with gcd(D,s)<C is at most
  ∏_{C≤p≤B, p prime} (1−1/p).
Indeed if any prime in that range divides s, it belongs to the gcd and is at least C; uniform residues mod D are uniform mod their prime product. The product tends to zero by the classical divergence of the sum of reciprocal primes (or Euler's product argument). The same is true with s+1 in place of s. By a union bound a proportion tending to one of all residues s have both gcds ≥C. This also holds when s lies in the fixed relative interval [δD,(1−δ)D], since its cardinality is asymptotic to (1−2δ)D and the total number of bad residues was o(D). Dropping its endpoints to ensure s+1 is inside loses only O(1).

The adjacent-rank c intervals above, over successive integer s in this range, partition the unrounded width interval between the endpoint critical ratios up to their shared boundaries. Their lengths are uniformly comparable to N/D, with constants depending only on t,δ. Bad s are o(D), so total width lost is o(N); rounding each interval to the integers loses at most O(D)=o(N) further widths. Consequently along this sequence of binary core factor counts, the proportion of integer appended dimensions c in the normalized fixed band
  N/(t+2−δ) ≤ c ≤ N/(t+1+δ)
for which EVERY secant rank has its expected dimension tends to one. The endpoint differences of order O(1) in F affect only O(N/D), and do not alter the density conclusion. This is a statement about dimension counts on a distinguished sequence of binary factor counts and large appended widths, not convergence of proof probabilities or a universal classification. It does not establish any omitted individual dimension, below-scale central regime, or arbitrary AOP.
