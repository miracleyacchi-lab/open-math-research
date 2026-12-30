# Equation-free local mixed ranks: Farey interval allocation for both adjacent true criticals
30 December 2026 JST. New exact arithmetic consequence of independently audited AOP-LowK-EquationFreeInnerProjection-LocalMixedBlocks.md, with exact residual interval bound for a defined wide-last low-k sector. No assumption arbitrary mixed quotient or no-equation at primitive width S (generally impossible). This is not full AOP or a proof-completion percentage. Independent parent review requested.

## 1. Literal both-critical interval theorem
Actual core has m≥3 factors vector dims≥2, ambient N, projective sum S. Choose integers k≥1, B=Dmax≥1, σ∈{1,…,S}, and set A*=(k+1)B, q0=A*S. Require actual generic A* affine base tangent independence; q0≤N−A*; genuine B_B coordinate code of size q0 (degree B in prior source), in whole actual grid or selected subgrid with other coordinates fixed. These are uniform genuine local block gates, independent of σ; q0≥(k+1)S≥every q used. Suppose adjacent residue strip
  Iσ=[α_-,α_+]=[(σ−1)/S,σ/S]
contains two distinct rationals β_-<β_+ with denominator≤B (reduced or any representation). Set R=N−kS−σ>0. Then for EVERY positive integer d in
  Jσ=[ R/(k+β_+), (R+1)/(k+β_-) ]
the actual format (core,d) has expected rank at ALL secants, with actual critical lower/upper witnessed at R and R+1 (if x exactly one endpoint, that perfect rank is among them). No need true q denominators themselves ≤B. All d literal within this interval.

Proof: at candidate R, q=N−R=kS+σ, q/S=k+α_+; choose partition d into full equal widths b_+ (denominator of β_+) and one optional remainder. Local column capacity per full b_+ is floor(qb_+/S)≥k b_++p_+, where β_+=p_+/b_+; remainder width w capacity≥k w+floor(β_+ w). Summing exact integer full widths gives total ≥k d+floor(β_+ d)≥R by d≥R/(k+β_+). Distribute all R actual active labels within these capacities. Each local owner count ≤ceil(q B/S)≤(k+1)B=A*, the actual local rank gates uniform q0, so true independence.

At candidate R+1, q'=N−R−1=kS+σ−1, q'/S=k+α_-. Partition d by b_- denominator of β_-. Required local row count ceil(q' b_-/S)≤k b_-+p_-, remainder ≤k w+ceil(β_-w). Sum ≤k d+ceil(β_- d)≤R+1 by d≤(R+1)/(k+β_-). Select these many active labels, others passive but still all radial constraints, local true fill, append extra actual tangent columns. Each count ≤A* exact. Common p physical tuple generic local rank opens intersect as prior (separate actual witnesses allowed), assign last vectors in disjoint coordinate blocks. Thus true upper fill. Signs: column capacity≤q d/S and row requirement≥q'd/S, so R S≤q d and (R+1)S≥q'd, equivalently R≤x:=Nd/(S+d)≤R+1. Also q,q'≥S since k≥1. Therefore both true criticals verified by actual tangent monotonicity even equality case. No assumption floor(R/d)=k needed (nominal k from q/S sufficient).

Natural entire critical cell for this σ is
  Iσ^d=[ R/(k+α_+), (R+1)/(k+α_-) ]
       =[ N/(k+σ/S)−S, N/(k+(σ−1)/S)−S ].
For d in its INTERIOR x strictly between R and R+1. Intervals for σ=1..S tile the full real wide-last sector
  [N/(k+1)−S, N/k−S]
with only shared endpoints, width N/[k(k+1)]. Verified Jσ subset of natural cell. If β_± are distinct denominator≤B, difference≥1/B², so length Jσ =
R(β_+−β_-)/[(k+β_-)(k+β_+)]+1/(k+β_-)
≥R/[(k+1)² B²]+1/(k+1).
In particular any good strip yields a genuine huge integer interval when R≫B², not sampled single format. If endpoints β equal strip endpoints (e.g. S=t(t+1),σ=t², β_-=(t−1)/t,β_+=t/(t+1)), ENTIRE natural cell covered; previous chosen d family is a subset. General strip cases exact inequalities, no primitive-width assertion.

## 2. Exact exceptional strip bound from Farey gaps
Fix 0<ε<1/2, suppose B²≥4S/ε. Define Farey sequence of all reduced rationals p/b ∈[0,1],1≤b≤B. Consecutive a/b<c/d satisfy bc−ad=1 and b+d>B, gap 1/(bd). Elementary proof: for any reduced a/b<1 choose largest d≤B with bc−ad=1 (modular inverse d≡−a^−1 mod b, c=(ad+1)/b; b1 endpoints trivial successor1/B from0). Then d+b>B by maximal d. Any strictly intermediate reduced fraction has integer vector expressed as positive INTEGER combination of (a,b),(c,d) by unimodular determinant, hence denominator≥b+d>B. Thus this c/d is the successor, no external theorem needed.

Call gap large if length>ε/S. Then bd<S/ε, max(b,d)>B/2, so min(b,d)<2S/(ε B). Put T=ceil(2S/(ε B))−1. Thus every large gap touches a Farey fraction denominator≤T; T≤B/2 by hypothesis. If T=0 no large gaps. Number such fractions ≤1+T(T+1)/2 for T≥1 (at b1 endpoints2, b≥2 count≤b). Each touches at most two gaps; at such small denominator b, other denom>B−b≥B/2, so each touching gap length≤2/(bB). Hence #large gaps ≤T(T+1)+2, total length ≤4(T+1)/B (b1 contributes≤8/B, others each denom contribute≤4/B; overcount fine). A closed interval length ℓ meets at most Sℓ+2 residue strips [ (σ−1)/S,σ/S ] (literal integer bound σ∈[S start,S end+1]). Therefore total number of strips meeting any large gap, call K_bad, bounded
  K_bad ≤ 4S(T+1)/B + 2[T(T+1)+2].
If T0 use K_bad=0. This is explicit, O(S²/(ε² B²)+S/(ε B)+1), no enumeration. If bound>S, truncate to S; no useful claim then.

Every other strip has no large adjacent Farey gap meeting it. Choose β_- first Farey fraction ≥left endpoint and β_+ last ≤right. Distances ≤ε/S respectively (if endpoint itself rational distance0). Since ε<1/2, β_+−β_-≥(1−2ε)/S>0, both in strip and denom≤B. So Jσ theorem applies. Its loss of length from natural Iσ^d:
left difference R/(k+β_+)−R/(k+α_+)≤R ε/(k² S);
right difference (R+1)/(k+α_-)−(R+1)/(k+β_-)≤(R+1) ε/(k² S).
Natural cell length ≤N/(k² S), R+1≤N. Thus continuous length not covered by our intervals in entire sector≤
   [K_bad N/S+(2N+1) ε] / k² .
Integer endpoints: union complement is ≤2S interval pieces and possibly endpoints, integer count ≤continuous length +3S (safe). Sector total integer cardinal≥N/[k(k+1)]−1. Hence exact finite analytic bound on ACTUAL integer d not yet certified by this method, not numerical sweep or claim failure/defect for those d. Other proofs may fill some. This is genuine residue interval structure, not count of AOP cases.

For example choose ε=(S/B²)^(1/3) when S/B² small enough (<1/8); then ε<1/2 and B²≥4S/ε (requires (S/B²)^(2/3)≤1/4, true). Divide continuous loss by N/[k(k+1)] to obtain O_k((S/B²)^(1/3)); integer term O_k(S/N). No assertion all d, and no use of failure fractions as proof-completion percentages.

## 3. Actual arbitrary-dimension growing-family gate
For fixed k≥1 and at least m0≥5 comparable large actual base axes, plus any fixed small/binary axes, S→∞, scaled subgrid N_I=Θ(S^m0), all m0 scaled dims Θ(S). Choose B=floor(c S^(1−2/m0)) with sufficiently small fixed positive c depending on k and actual aspect constants. q0=(k+1) B S. Prior no-bad B_B code condition in selected subgrid:
 C_m0 q0(2B)^(m0/2−1)/sqrt N_I
 =O((k+1)c^(m0/2))≤1/2
for small c, B≤min scaled dims eventually. Fix coordinates of all additional small axes and obtain same actual full-grid monomial code. Actual base A*=(k+1)B far-subgeneric independent via BC (A*=O(S^(1−2/m0)), N/(S+1)−(S+1)=Θ(S^(m0−1))); room q0≤N−A* true eventually. All uniform hypotheses §1. B²/S=Θ(S^(1−4/m0))→∞, so §2 applies ε→0. Consequently a rigorous interval theorem certifies BOTH critical ranks (all secants) on all explicit Jσ, covering the wide-last sector [N/(k+1)−S,N/k−S] except an analytically bounded residual of relative length O(S^{-(1−4/m0)/3}) plus vanishing integer endpoint correction. This addresses arbitrary large comparable axes, arbitrary number/dims of fixed extra axes, exact low k and high σ except strips near small Farey denominators. Does NOT solve every such dimension, particularly primitive near-perfect endpoints or m0≤4 automatic code gate. No Lean or full AOP result. Independent review requested.