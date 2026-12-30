# Positive bounded half f, near-square A=n+1: two-extra pure-spare literal pooling

30 December 2026. New actual geometry candidate improving ONLY the donor-level capacity/rounding in accepted AOP-2-HalfNearSquare-PositiveBoundedF-SelectedLabelDominance-DualArrow-ActualLiteralShift.md and chain no-rounding addendum. n>=3,A=n+1,d=n-1,P=2n-1. Same actual positive paired right scalar module, two-pole selected-label dominance, true low clusters, canonical tall moment map. Does not claim A>n+1, negative f, or a general lower/upper classification by itself. No finite rank matrices or numeric global B_a promotion.

## 1. Exact grouping and capacity

Prior oriented positive bounded f notation: e0=z-h>=2 extra low donors, h dedicated low donors one per high target; C=w-E=g+f>0; exact e0 E=h(C+F)+Delta with F=(n+1)P. Pair up e0 extras into p=floor(e0/2) pairs and optionally one singleton eps=e0 mod2. For selected-data/low cluster purposes, attach the singleton to one pair (group of 3) if eps=1; all other selected groups size2. Literal pooling only within each PAIR, singleton uses previous exact dual-arrow no-rounding proof. Every high target assigned either a pair or singleton group; all pairs' target sets and singleton target set disjoint. Within each pair with H targets split their MOMENT assignment to two extras by balanced D1,D2=floor/ceil(H/2), D1+D2=H; singleton D=H.

Sufficient exact group constraints:
 Pair: H>=max(4,ceil(C/(n+1))), H(C+F)<=2E.
 Singleton if present: H>=max(2,ceil(C/(n+1))), H(C+F)<=E.
 Also EF>=C(C+F), ensuring for pair Dmax<=H/2+1 <=E/C (indeed H/2<=E/(C+F), difference E/C-E/(C+F)>=1). Therefore each D_j<=floor(E/C) so exact tall moment constraints apply every chain; D_j>=2. Pair and singleton min sizes ensure actual low clusters as prior.

Integer distribution across groups exists whenever each minimum<=its capacity floor, aggregate minimum<=h<=aggregate max
    h<=p floor(2E/(C+F)) + eps floor(E/(C+F)).
In particular sufficient rounding margin Delta>= (p+eps)(C+F) replaces old e0(C+F), up to nearly factor2. This is aggregate capacity rather than each moment-assigned donor individually having D_j(C+F)<=E. Exact target labeling and group capacities integer, no fractional marks.

Selected label counts as in prior: any 2-extra group H<=2E/(C+F), any triple pair+singleton total<=3E/(C+F). Thus q_sel=(2n+1)sum D_j + n*b0 <=3E/P+3n<K, since g=nP,P>=5. Actual two-pole selected-label dominance, common full actual scalar tuple open across groups, low elimination in their 2/3 extra cluster and each dedicated set D_j separately, unchanged. Retain parent K>=Af, positive dimensions and all other physical gates.

## 2. Exact moment kernel and genuine pure spare on BOTH extras

For each high H retain exactly original moment coefficients (1,theta_H) for dedicated y_H and (0,1) for its assigned extra x_j (other pairs zero moment). Actual degree<=1 interpolation at genuine two poles realizes these. Canonical tall inclusion/shift right maps on common R=C^E partition into C chains length L_i balanced, sum E. For each j, D_j distinct nonzero theta impose exact evaluation constraints and normalized kernel basis G_j chain coefficients of length L_i-D_j. At finite distinct theta this is genuine full moment rank; as theta->0, normalized exact kernel columns tend to x_j=G_j supported on first L_i-D_j positions of each chain, y_H=-u G_j shift as prior. No singular finite kernel assumed.

Now for high targets of a pooled pair (extra donors 1,2), add TRUE spare polynomial T b_(H,1) N_*(u), T b_(H,2) N_*(u) to both respective extra-donor N_Hj, where N_*=(u-zeta1)(u-zeta2). This is legal degree2<=n-1. If H moment assigned to extra1, extra2 still gets this spare-only polynomial (zero at both poles), and vice versa. Set dedicated donor's spare zero for pooled targets, all other pair connections zero. Thus EXACT moment equations unchanged; only physical leading literal rows changed. b_(H,j) independent scalars for each pair donor and target, nonzero on generic rank opens. Shared across the n+1 physical labels of a high target, not independently per label.

At fixed finite theta normalize literal rows by T and take T->infty, then theta->0 on exact kernel chart. At each actual high label s of target H, limiting literal polynomial rows on pooled extra kernel are EXACTLY
    sum_i X_(s,i) h_(lambda_i,s)(u) [
       b_(H,1) J_(1,s)(u) G_(1,i) + b_(H,2) J_(2,s)(u) G_(2,i)].
Here J from actual spare/source polynomial, degree d=n-1 for each donor, same formula/dominance as accepted prior (choose P_source proportional N_*+(u-s)J to realize arbitrary generic J at that individual s). Both donor X row factors are SAME physical scalar X at label s; no per-donor X freedom. J1,J2 generically coprime; each individual J value may be generic on common source-node open; we only impose finite nonempty individual open conditions, not joint arbitrary J across all labels.

## 3. Pair allocation in common and unique active G coordinates

For pooled pair H targets, let L=(n+1)H physical high labels. Available G coordinate index sets across the actual shared R basis are prefix sets of each chain; nested because D1,D2 differ by at most1. Their total sizes R_j=E-C D_j. Common count R_min=E-C Dmax, exclusive count |R1-R2|. By pair total capacity
 R1+R2=2E-C H >=F H=P L.
Since Dmax<= H/2+1/2, E>=(C+F)H/2,
 R_min >= F H/2-C/2 >= (n-1)L
by (n+1)H>=C. Choose (n-1)L distinct COMMON indices, disjoint n-1 for each label. These indices used by BOTH donors' G columns at that label. Call these its pair-pivot positions. No other label uses these indices as any additional position. At label s, the n-1 h polynomials there span H_s of dimension n-1 in Poly_d by true distinct lambda Vandermonde. Actual J1 H_s and J2 H_s independent: gcd(J1,J2)=1, both J outside H_s, since J1 h1=J2 h2 implies h1 proportional J2,h2 proportional J1 (degrees d), hence zero. These are nonempty actual generic J open conditions (fixed H_s, independent two source polynomials at this label), as noted. Thus pivot columns fill 2n-2 of its P=2n-1 literal rows. Set X values1 on these positions and later its ONE additional singleton index.

Remaining common index count U=R_min-(n-1)L>=0, exclusive indices count Kx=|R1-R2| (only larger donor active there). Exact remaining total available columns 2U+Kx>=L. Allocate L singleton *columns*, one per physical high label, using either one exclusive slot, one common slot selecting single donor, or a common position reused by TWO labels selecting one donor column for each. Choose z=min(Kx,L), remaining L-z<=2U; allocate floor((L-z)/2) doubled common positions and possible one single common, z exclusive positions. Doubled label pairs always from DIFFERENT high targets H: among L=(n+1)H labels with equal groups size n+1 and H>=4, there is a pairing of all labels except possibly one with partners from different groups (e.g. circular ordered groups, pair corresponding halves, or elementary complete multipartite matching, max group size<=L/2). Select as many disjoint pairs as needed and remaining singleton labels. Each label uses only its own singleton coordinate index plus own n-1 pivot positions. All singleton indices disjoint from all pair pivots; doubled slots shared by exactly two labels. True common X row hence respects both donors automatically.

For any singleton index i at a label, h_i not in H_s by n distinct lambda polynomial basis. Each donor's singleton product projects NONZERO into one-dimensional quotient by pivot span J1 H_s+J2 H_s. Indeed if J1 h_i = J1 h1+J2 h2 with h1,h2 in H_s, then J1 divides h2, degree d implies h2 is scalar J1, but J1 outside H_s implies zero; then h_i=h1 contradiction. Transpose J1/J2. Thus exclusive or single common index contributes the final independent row immediately on chosen column. 

For doubled common index used at labels s,s' from DIFFERENT high targets H,H', after quotient each label by its own pair pivot span, the two G donor columns at that index have actual 2x2 scalar matrix
 [ b_H1 A_s, b_H2 B_s ; b_H'1 A_s', b_H'2 B_s' ],
all A_s,B_s,A_s',B_s' nonzero by preceding argument; quotient spans invariant under nonzero b scalings. Because H differs from H', determinant has two distinct monomials in actual independent spare scalars and not identically zero. All double-slot determinants and nonzero b conditions meet on common parameter product (even if some H participate in many pairs, each individual polynomial nonzero). This does not assume independently arbitrary J at different labels, and actual X row controls both donors jointly. Pair pivot columns from other labels have disjoint coordinate indices, so legitimate row reduction into one-dimensional quotients leaves exact block-diagonal singleton contributions (single or 2x2). Hence full P L literal row rank on genuine paired extra kernel. Unselected G columns harmless (row sign). 

## 4. True lift, singleton and finite bound

For singleton subgroup use previously accepted dedicated/extra spare shift argument, exact capacity H(C+F)<=E and (n+1)H>=C ensures no per-chain pair loss addendum. Its spare connections disjoint from pair subgroups. In triple selected-data group attach singleton only for extra low cluster; no literal or moment coupling needed across subgroup. Actual physical all group's rows independent on special common low reserve and moment maps, after finite nonzero theta and finite large T (leading matrix limit nonzero then finite). Release special selected label data via parent genuine joint dominance on one group; group rank-open same actual global tuple, intersect all disjoint groups and true right-module conditions. Actual low + moment + literal full row implies true floor by prior conormal lift. No extra marks or hidden spare per label.

Finite sufficient positive-f affine thresholds for this variant may use:
 K>Af, e0>=2, EF>=C(C+F), every group capacity>=its minimum, aggregate h>=p H_min,pair+eps H_min,single, and Delta>=(p+eps)(C+F).
Then group integer allocation exists, above exact capacities. For fixed separated or near-square positive f with prior actual h/E limits and Delta strictly growing, eventually these hold; old geometric proof already eventual, new result is a strict quantitative rank-capacity strengthening. No conclusion for A>n+1; quotient singleton space then >1 and needs separate analysis. No numerical global B_a promoted.
