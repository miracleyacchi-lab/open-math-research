# Equation-free actual blocks: larger B_D code via alteration and a top-residue adjacent-critical family
30 December 2026 JST. New corollary/extension of independently audited AOP-LowK-EquationFreeInnerProjection-LocalMixedBlocks.md. No relay-chain overlap with four lane. Independent root review requested; explicit shape family and code bounds only, no unrestricted AOP.

## 1. Alteration proof for larger B_D coordinate sets, and fixed small axes
Let m≥3 actual mixed alphabet sizes a_i≥2,N=∏a_i, degree D≥2 with D≤a_min. As prior source, a multiset marginal collision of degree≤D after cancellation entails a stopping subset of t between2 and2D distinct sampled labels, each axis every used coordinate occurs≥2. Avoiding t2 also rules out duplicate tuples. Sample L distinct-label tuples independently uniformly (duplicates allowed initially). Expected number of stopping subsets at any t is bounded by
  [C_m L t^(m/2−1)/sqrt N]^t,
  C_m=exp(1+m/2),
by prior exact per-axis occupancy bound and union count. Sum t=2..min(2D,L). If this sum < L−q0+1 (e.g. ≤L−q0), there exists sample with at most L−q0 bad subsets (integer expectation pigeonhole). Remove ONE label from each bad subset (some already removed, so at most that many deletions). Every stopping subset among remaining would have been bad in original and met a deletion; impossible. Thus ≥q0 distinct actual tuples remain B_D. If expectation < L−q0+1 not ≤ integer, there is still sample with integer count≤L−q0 because otherwise all counts≥L−q0+1. This is a true alteration existence proof.

Explicit simple gate: q0≥4D, L=2q0, and
  C_m (2q0) (2D)^(m/2−1) / sqrt N ≤ (q0/(4D))^(1/(2D)).
Write F=(q0/(4D))^(1/(2D))≥1. Each t term≤F^t≤F^(2D)=q0/(4D), number≤2D−1, expected bad<q0/2<q0. Thus at least q0 codewords. For FIXED D this permits q0 order N^{D/(2D−1)} with sufficiently small constant (solve q0^(1−1/(2D))≤sqrtN/[2 C_m (2D)^(m/2−1)(4D)^(1/(2D))]), stronger exponent than prior no-bad sampling N^1/2; for growing D gain small. This does not remove global block allocation gate.

Useful mixed-dimension removal of D≤a_min: choose any subset I of actual factors with |I|≥3 and all a_i≥D for i∈I. Construct B_D code using only that subgrid (prior random or alteration with its product N_I and count m_I), fix any one coordinate in all other factors. Any full marginal collision would restrict to one in selected subgrid, impossible. Thus same q0 actual coordinate code in full N grid with small/binary axes elsewhere. Independent tangent-rank and room gates remain for actual full core; only code supply can ignore fixed small alphabets. Similarly deterministic finite-field or distance codes can be supplied in any chosen actual subgrid. No assumption actual grouped alphabet = product without code verification.

## 2. Exact ordinary top-residue adjacent-critical family
Fix ANY actual m≥3-factor core vector dims≥2, projective sum S=t(t+1) for integer t≥2, N=product, with N≥16S³. Choose integer 2≤k≤S−2. Put
  σ=t²=S−t,  q_mid=kS+σ−1/2,
  d*=NS/q_mid−S,  d=nearest integer to d* (either if tie).
This chooses one actual appended dimension d, no sweep. Let Dmax=t+1, A*=(k+1)Dmax, q_inner=max(kS+σ,A*S). Sufficient extra gate: a genuine B_Dmax coordinate code of size q_inner in full core (e.g. previous source or §1, in whole grid or selected subset). Then EVERY secant rank of the actual chosen format (core,d) has expected dimension. Here lower critical residue σ within t≈sqrt S of top S, upper σ−1, where scalar-section ruling gate can typically fail. This is not all d or all top residues.

Arithmetic:
q_mid<S² because k≤S−2, σ<S. S+d≥NS/q_mid−1/2≥16S²−1/2, so d>8S. Real q_real=NS/(S+d) differs from q_mid by ≤q_mid/[2(S+d)]≤S²/[2(16S²−1/2)]<1/16 (nearest d). Thus kS+σ−1<q_real<kS+σ. Real critical x=Nd/(S+d)=N−q_real ⇒ exact r_lower=N−kS−σ, r_upper=r_lower+1, strict nonperfect. For either r actual |Sr/d−q_real|<S/d<1/8 (since |r−x|<1, Sx/d=q_real). Consequently θ=Sr/d−kS ∈(σ−3/4,σ−1/4) contained in (0,S), since σ=t²≥4 and σ≤S−2. Hence k=floor(r/d), H=r−kd strictly between0,d. Literal q=N−r is kS+σ on lower and kS+σ−1 on upper, both ≥S.

Exact reduced denominator of q/S:
  gcd(σ,S)=gcd(t²,t(t+1))=t,
  gcd(σ−1,S)=gcd((t−1)(t+1),t(t+1))=t+1.
So lower denominator t+1 and upper t; both ≤Dmax. Use prior equation-free block allocation with full denominator widths and possible remainder; no fractional loss because all full blocks integer capacity, both signs floor/ceil exact. Uniform actual A* enough for ceil(qDmax/S) at either rank. Actual base A* affine tangent independence by BC Cor3.5 far lower: A*≤S² (Dmax≤S,k+1≤S−1), while N/(S+1)−(S+1)≥16S³/(S+1)−(S+1)>S². (Primary BC exact theorem previously independently verified.) q_inner≤S³ from A*≤S² and qmax<S², and N−A*≥16S³−S²>S³ by gate. Thus local room max(q,A_l S)≤q_inner≤N−A_l for every block, same B_Dmax code. Local true mixed theorem gives each block expected under exact integer allocation. Combined actual r_lower independence and r_upper ambient fill, so all ranks by genuine subsets/extension.

This family is nonvacuous at arbitrary integer t→∞ with ≥5 positive comparable large actual base axes and any number of fixed extra axes. E.g. for m0≥5 choose m0 projective sizes floor/ceil((t(t+1)−sum_fixed)/m0), giving actual vector dims≥2 and total S exact, all m0 dims Θ(S), fixed other dims arbitrary. N=Θ(S^m0), N≥16S³ eventually. For fixed k≥2, Dmax=t+1=Θ(sqrt S), q_inner=O(k S^1.5). Use code in m0 scaled subgrid (other fixed coordinates), Dmax≤min scaled dims eventually, N_I=Θ(S^m0). Prior no-bad condition
  C_m0 q_inner (2Dmax)^(m0/2−1) / sqrt N_I = O(k S^(1−m0/4))→0
as m0≥5. Thus actual code guaranteed for all sufficiently large t without alteration needed; far tangent independence/room automatic. Can let k grow as long as literal gates hold (e.g. k=o(S^(m0/4−1)), k≤S−2). Small fixed factor dimensions never obstruct selected-subgrid code. For all four comparable scaled base axes the exponent0 constants may fail, so no automatic claim. This is genuine broad near-unbalanced wide-last low-k family under exact all-sign proof, independent of high-σ base-locus restrictions.

More generally if S=A B with gcd(A,B)=1 and choose any σ∈[2,S−1] satisfying A|σ and B|(σ−1), then adjacent denominator ≤B/A respectively. Same chosen d rounding with k≤S−2,N≥16S³, Dmax=max(A,B), A*=(k+1)Dmax, exact code gate (and Dmax≤S trivial) applies. Such neighboring divisor condition necessarily requires Dmax²≥S since A B=S, so square-root scale natural for both signs via denominator method. No assertion every S has suitable balanced coprime split or every σ covered.

## 3. Intrinsic obstruction to full primitive denominator from no-equation method
Even a noncoordinate arbitrary projected true X cannot have NO degree-D equations unless
  binom(q0+D−1,D) ≤ ∏_i binom(a_i+D−1,D)
by actual dimensions of Sym^D(W0*) and H^0(X,O(D,…,D)). For fixed m and all base dims comparable S, local D∼S and required q0≥A0 S∼D S∼S² (fixed k≥1 with needed active count∼D), left binomial grows as exp(Θ(S log S)) (e.g. ≥(q0/D)^D), right ≤exp(O(S)) (each binomial ≤2^(a_i+D−1), fixed m, Σa_i=S+m). Violated eventually. Thus no full-width primitive denominator O(S) solution can be obtained just by improving B_D code under current local determinant degree gate. Need relay/smaller-degree physical minor or other geometry. This limitation not a defect assertion. Independent review requested.