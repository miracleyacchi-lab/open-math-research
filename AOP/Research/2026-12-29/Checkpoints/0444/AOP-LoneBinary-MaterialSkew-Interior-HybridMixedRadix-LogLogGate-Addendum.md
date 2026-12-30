# Hybrid pair-bank mixed radix improvement: d / log log b → ∞

Immutable further arithmetic addendum to `AOP-LoneBinary-MaterialSkew-Interior-HybridHighRadix-BinaryBanks-LogDGate.md` and `AOP-LoneBinary-MaterialSkew-Interior-HybridRadix-SquareRootLogGate-Addendum.md`. Same actual material-skew interior scope and exact adjacent rank proof. New candidate growth gate d/log log b→∞, all earlier other hypotheses retained. No physical change, only exact denominations. Independent audit required.

Use S=d+b−1∼b as in main source. With natural log and large S set
    J = ceil(log_2(log S)) + 10,
    X = floor(S/J²),
    w_0 = 1.
While w_l<X/16, choose integer radix R_l=floor(sqrt(X/w_l))≥4 and w_(l+1)=R_l w_l. Otherwise stop at w_* = w_n≥X/16. Thus each step is strictly increasing integral, and weights divide their successors. For t≤S, exact mixed-radix division of t mod w_* uses one digit j_l∈{0,...,R_l−1} at each l with weight j_l w_l. The top quotient u=floor(t/w_*)<=(16 S/X) is encoded in binary as weights 2^i w_*. All are exact edge weights and all nonzero pieces assigned to the same original source/destination (including dummies).

Number of mixed-radix levels n≤J. Indeed, on each step sqrt(X/w_l)>4 so floor≥half its argument, hence w_(l+1)≥(1/2) sqrt(Xw_l). For z_l=log(X/w_l), z_(l+1)≤z_l/2+log2. If continued n0=ceil(log_2(log X)) steps, z_(n0)≤1+2log2<log16, contradicting need to continue. Thus stop within n0+1≤J. X∼S/J² and grows, so w_*≥X/16≥S/(32J²) eventually. Top binary bit count O(log J); largest bit weight that can occur ≤S and total of bit weights <2S.

Crucial ALL low-digit pool sum, with fixed high slot count D and bounded greedy color palette P0 per level/digit (unchanged):
    Σ_{all possible low colors} pool length
      ≤ D P0 Σ_{l<n} Σ_{j=1}^{R_l−1} j w_l
      = (D P0/2) Σ_l w_l R_l(R_l−1)
      ≤ (D P0/2) n X
      = O(S/J)=o(b).
The inequality uses R_l² w_l≤X exactly by its definition. It is valid even if initial radix ≫d; no hidden bound by digit alphabet size is needed. All actual low pools are therefore GLOBALLY disjoint in one o(b) palette, as the main physical hybrid proof. Within each slot/level, each high has at most one low digit across ALL digit types, total traffic≤H, so greedy traffic multiplexing groups into O(H/T)=O(1) genuine 2D A planes per slot/level. Thus O(n)=O(log log b) active low-digit planes, independent of huge type alphabet. Each group's common-label pool o(b), assigned to distinct eligible high groups not selecting that plane (H−W_G=Θ(b)), at most one label/plane/high, all owned low-digit B coordinates distinct globally and never in those selected plane pools. Actual color traffic per plane bounded by 2T as before.

Top quotient's O(log J) bits use exact earlier low-owned binary-type construction with its constant subdivisions/color cap, global high-digit B palette ≤b/4 disjoint from low digits, per-low common owners and per-high selected pair planes O(log J). Genuine actual A-axis costs, per-owner pair/common counts and same-high forced B axis exclusions in the combined product now O(n+log J)=O(log log b)=o(d). This fits h,k∼2d/(1+ρ), d−h=Θ(d), and all actual per-plane traffic and B pool bounds remain strict. All actual high selected/owned/unowned plane rank cases, low incoming and own high-digit color cases, common-sum relation basis, and exact physical one-owner-per-whole-block transfer from main hybrid proof therefore apply literally. No new compatibility or generic independent conormal requirement. This proves the strengthened arithmetic scope conditional only on independent acceptance of main hybrid physical integration.

No assertion of d=O(log log b), tiny endpoints, growing material aspect, or global AOP. The recurrence yields double-exponentially increasing weights up to fixed-o(S) top scale while costing O(log log S) levels and total common B volume o(S).