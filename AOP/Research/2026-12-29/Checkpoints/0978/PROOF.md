# An unbounded signed near-perfect band: actual two-stage repairs at D0±2s for all admissible shifts

Mathematical addendum candidate, no Lean or universal AOP. Generalizes exact nested-support near-perfect proofs PLUS SHA3af8694e7b6da2cf449bebe61e2fe1017115f9e4efa33dd78394f2410588d655 / MINUS SHAe0b4651c4ca425b247c7f6ff9e8b30c784e2f5d93cb521543611f3599d2fa6d5, using general two-stage actual no-spill theorem SHA4b614bece01dd586a1c1047eb843eaaedafd7db189587c28eaf341178248a92a. Proof statements reproduced with changed parameters and exact capacity inequalities below. No inference pending independent audit; not simply extrapolating from s=1 or prior sampled widths. Original perfect CP0953 source SHA4048fc09b149f32c8e6d85385a3892184edfbf248ea03774949ae236c8e89d84.

## Actual gate

Physical core W at least two ordinary Segre factors, each dim>=2, product P, affine tangent width e=S_B even>=8. Let a=(e−2)/2, d0=2P−2e+2, r0=e d0/2. For ANY integer s>=1 require
\[
 \ell=es−1,\quad t=2e−3,\quad G=\ell(t+1),\qquad G\le P−e+1−2s. \tag{G}
\]
This exact inequality is stronger than needed in plus case but handles both. In particular d_±=d0±2s>=2 even and all physical widths. CP0953 provides perfect rank r0 at W,D0,E=e because moving D0 axis receives e/2−1=a private pure labels per occupied cell, matching actual surplus. More importantly, all ordinary secant ranks of EACH actual original format W,d0±2s,e satisfy expected dimension. No frozen s: the exact band of s is
\[
 1\le s\le \left\lfloor\frac{P+e−1}{2e(e−1)+2}\right\rfloor, \tag{B}
\]
obtained by expanding G=(es−1)(2e−2); this grows without bound when P/e² grows (e.g. any fixed physical core order≥3 with jointly scaling dimensions for which e even). Assertion only this band, not wider shifts.

True critical arithmetic sign σ∈{+1,−1}, d=d0+2σs:
\[
 S=d+2e−2=2(P+σs),\quad \frac{deP}{S}=r0+\sigma \frac{e(e−1)s}{P+\sigma s}.
\]
Strictly positive fractional increment is <1 for BOTH signs: (G) gives P−s >= 2e(e−1)s−2(e−1)+e−1+s = 2e(e−1)s−e+1+s, which exceeds e(e−1)s since s>=1,e>=8. Thus lower/upper r0, r0+1 for plus, and r0−1,r0 for minus. The common perfect anchor r0 gives lower independence by actual old D inclusion at plus sign (2s transverse D copies of independent r0 complementary pure marks, generic pure span since r0<=eP), or upper fullness by actual surjective D projection at minus sign, exactly as prior proof. Only rank r=r0+σ needs repair.

## Generalized binary roster constructed without giant matrices

At actual D×E coordinate specialization binary occupancy p_ij∈{0,1}. Let ℓ special rows R_i=a+1−σ, rest R_i=a+1. Let α_i=1 special, else0. Exactly one β_j=1, else0. Require column count
\[
 C_j=P−e+1+\sigma\beta_j =d/2−\sigma s+\sigma\beta_j.
\]
The sum from rows d(a+1)−σℓ=r0+σ, equals sum of those columns (de/2−σ se+σ). Actual independent base singleton tangent and actual neighbor pure padding give true raw cell count R_i+C_j+(e−2)p_ij (same as prior). Occupied surplus k=a−σα_i+σβ_j, empty deficit q=a+σα_i−σβ_j. Both positive for all α,β∈{0,1}, a>=3. Row signed room is exactly −σ in normal rows and σ t in special rows. β only one column independent of shift. These are true K/Q dimensions, not raw heuristic.

For plus: in each special low row occupy common S0 of a columns. Assign t distinct normal high rows per special, each S0 plus one extra j. Per group extra multiplicities ≤a+1−β_j (true selected target capacity), total t. For minus: each special high row occupies common S0 of a+2 columns, each assigned normal row S0 minus one removed col j; removed multiplicities ≤a+1−β_j (true selected source capacity). Both allowed column sets size a+2, each capacity>=a and a(a+2)>=t. Thus such deterministic multiplicities exist. Need G=ℓ(t+1) disjoint grouped rows; (G) ensures G<=min C_j and <=d−max C_j for BOTH signs: minus tighter d−Cmax=P−e+1−2s, and plus min C=P−e+1, d−Cmax=P−e+2s. Thus G<=d, and grouped column counts G_j∈[0,G] leave remaining requests C_j−G_j∈[0,U=d−G]. Remaining row degrees all a+1, exact total requests U(a+1). The same cyclic assignment (M_j consecutive distinct row slots per column modulo U, concatenate all columns) gives exact binary roster. No enumeration over d rows necessary for proof.

## Actual rank repair and capacity after D-no-spill on all shifts

Assign one D unit for every nested source/target pair, F=ℓt units. In plus one occupied source extra j in each normal row to special low empty j, choose source incoming actual owner p in shared S0. In minus special high occupied j to normal empty removed j, choose p in S0\{j}; for same j distinct at source possible since at most a+1−β_j <=a+1=|S0\{j}|. The same literal owner can be used for different destination D coordinate rates (never same rate twice). At each pair all occupancies identical except its one j, so every other actual derivative block of rate has source K=0 or target Q=0, including owner's own base tangent target occupied. Thus truly no active spill, even when physical rates on same owner to different destinations are added. Source rows chosen distinct with total ≤true k, target probes distinct with total≤true q. First D control rank F, actual residual K/Q localized per cell by true deleted-column/probe independence. For plus residual row room all ≤0 (special rows and assigned normal 0, others −1); for minus all ≥0 (special and assigned normal 0, others +1).

Second E moves within each D row match every residual Q (plus) or K (minus), capacity enough by row-sign result. At each source genuine outside-row pool count C_j−1 ≥ P−e−1. Exclude all first moved physical owner IDs (at most F), leaving >=a+1: from (G), P−e−1−F >= (G−F)+2s−2 = ℓ+2s−2, with ℓ=es−1>=e−1>=a+1. Original source surplus≤a+1. Choose distinct source labels and distinct probes per recipient, across different source columns disjoint; all second probes distinct from first labels globally excluded. The precise combined source literal deletion and recipient literal private probe rank independent opens hold simultaneously. Thus after projecting second actual E control into the TRUE first D residual K/Q, local independent rank at least requested units per row; one common physical tuple + rates by simultaneous nonempty open intersection, block diagonal by E movement along fixed D row. Original tangent rank increases by actual η Schur of Φ_D+ηΦ_E and then actual τ physical Schur (two separate parameters, not sum of unrelated gain counts). All Q consumed in plus, all K consumed in minus. True new critical equality at r0+σ, therefore all ordinary ranks as claimed from exact adjacent ranks.

## Genuine growing band examples and limitations

Example core (11,11,11,12), P15972,e42,d0=31862, exact smax=floor((15972+41)/(2*42*41+2))=4: all widths d0±2,±4,±6,±8. Example core (7,7,7,7,7,8), P134456,e38,d0=268838, smax=47: 94 new signed widths at once. More generally for fixed base factor count≥3, choose all dimensions h≥5 adjusted by at most1 for e even; as h→∞, min all physical axes grows, d0~2P, e linear in h, and smax proportional to h^(base_count−2), unbounded. This lets the actual width difference itself grow, not finite-shift enumeration. It is not a proof all dimensions around perfect and does not cover δ beyond1. Exact arithmetic tests only in check_arithmetic.py (compressed, no tensor matrices). Both independent proof audits of prior near-perfect and two-stage theorem needed before acceptance of this addendum. No H3/Lean work.
