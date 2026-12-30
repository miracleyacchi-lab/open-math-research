# Explicit unconditional cubic-product gate for actual binary factor

Corollary of independently audited exterior-free κ-collision all-sign theorem (AOP-AllFactors-ExteriorFreeBinary-KappaCollision-AllSigns-ActualHessianPairs.md + TaylorQuotient-Corrigendum) and published Blomenhofer–Casarotti Corollary 3.5. Mathematical corollary for independent arithmetic audit; no novelty priority claim.

For any actual binary factor and arbitrary core factor vector dims n_f≥2, put L=Σ(n_f−1), S=L+1, N=∏n_f. If
  N≥(3L+1)(L+1)(L+2),
then every secant rank of the pure format 2×n_1×...×n_m has expected dimension, unconditionally. No max-factor balance bound, no hypothesis about prior AOP full closure for core, no external labels.

Proof. The affine core Segre cone has dimension S, is irreducible and invariant under product GL action, acting irreducibly on W=⊗V_f. Blomenhofer and Casarotti, *Nondefectivity of invariant secant varieties*, arXiv:2312.12335, Cor.3.5 (primary preprint https://ir.cwi.nl/pub/34766/34766.pdf pp.5–6, checked exact statement), guarantees actual pure tangent independence at all integer g≤N/S−S by Terracini. Set g=floor(N/S)−S. For either adjacent critical rank p=floor(2N/(L+2)) or ceil(2N/(L+2)), write x=N/(L+2). If p odd p=2k+1, then 2x−1<p<2x+1 (also true when 2x integer), so x−1<k<x. Thus
  g−k+1 > (N/S−1−S)−N/(S+1)+1
           = N/(S(S+1))−S
           ≥ (3L+1)−(L+1)=2L.
Also k>x−1≥(3L+1)(L+1)−1, so k≥L+1≥κ+1 whenever 0<κ<L. These satisfy actual linear stationary and owner-count gates. If adjacent p even 2k, then k≤x+1/2, g≫k (same cubic inequality gives g−k≥2L−1), enough pure independence for exact grouped equal occupancy rank (each coordinate k actual owner tangents plus k opposite simple radials). For odd rank e≤0 or κ≤0, same elementary grouped expected rank as prior; interior 0<e,κ<L use collision proof. Lower floor implies all smaller ranks by deleting actual tangent blocks; upper ceiling implies all larger by adding marks.

H2=Σ_{f<g}d_f d_g≥2L is AUTOMATIC under cubic product inequality. Here d_f=n_f−1≥1, m=max d_f, D=L−m. If D≤2, N=(m+1)∏_{other}(d_f+1)≤4(m+1)≤4(L+1), contradict cubic inequality. If m≤2, H2=(L²−Σ d_f²)/2≥L(L−2)/2, so H2<2L forces L<6. If m,D≥3 and H2<2L, then mD≤H2<2(m+D), i.e. (m−2)(D−2)<4, hence L≤8. Thus except impossible D≤2 branch, H2<2L forces L≤8. But N≤2^L (d+1≤2^d), and for L=1,...,8 direct integers 2,4,8,16,32,64,128,256 are all smaller than respective (3L+1)(L+1)(L+2) [24,84,200,390,672,1064,1584,2250]. Contradiction. All collision gates automatic.

If actual core full expected lower known independently, use g=floor(N/S) instead of BC and improve sufficient bound to N≥2L(L+1)(L+2) by same strict arithmetic (also enough for k≥L+1 and H2≥2L; small L impossible check similarly). This latter variant is conditional on genuine core lower proof, not circular.

This covers arbitrary changing-aspect formats with an actual binary axis and N/L³ exceeding ~3, including strong skew if core product still satisfies threshold. Does not address binary formats below cubic product threshold or arbitrary chosen nonbinary axis remainders. Prior overlapping accepted results remain valid. No Lean or universal AOP.