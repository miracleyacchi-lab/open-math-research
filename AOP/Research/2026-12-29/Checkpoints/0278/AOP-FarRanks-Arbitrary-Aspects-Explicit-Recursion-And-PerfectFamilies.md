# Explicit far-rank recursion for arbitrary fixed aspect ratios and perfect equal-rounding application

Characteristic-zero tangent proof. Base 3-factor argument is in the spirit of Lickteig's 2×2 position specialization; primary reference T. Lickteig, *Typical Tensorial Rank* (1985), Theorem 3.3 and Lemma 3.1, PDF https://people.tamu.edu/~jml/lickteig.pdf pp. 103–107 of journal numbering. We prove both sides directly here, not rely on generic-rank upper bound for subabundant independence. Then straightforward last-axis induction yields explicit lower/upper bounds asymptotically exact for all fixed positive aspect ratios and any fixed number≥3 of factors (away from relative critical gap). Applied to relaxed triple matching, this removes near-equal-ratio sandwich restriction for a large class of perfect formats. No priority claim; possible prior derivation of same far bounds. Independent audit requested.

## 1. Exact two-side 3-factor block proof (even dimensions)

Let affine dimensions n≤m≤l, all EVEN, n≥2. Put x=nm/(n+m+l−2), and t=floor x (column) or ceil x (row). Since n+m+l−2≥2m for n≥2,m≤l, we have t≤n/2≤m/2 for both signs (n even). Target r=l t.

Split factor C dim l into l/2 fixed 2D subspaces. Place exactly 2t marked pure points in each C block, their other factor vectors unrestricted generic. For each C block separately, projected tangent image consists of its own 2t full tangent spaces in A(n)×B(m)×C(2), plus (l−2)t genuine rank-one A×B products from other C blocks tensored with whole C(2) directions. This is exact decomposition of original full tangent source per A/B/C derivative directions, no missing radials; each point's derivative directions into every different C block are 2D fibers. To prove rank on one such C block, specialize B into m/2 2D subspaces. Put TWO of its own C-block marked points in each of t different B blocks, ZERO in others. Other C-block marks' A×B pure positions may be specialized into arbitrary B blocks with counts q_j, total (l−2)t. At a B block within chosen C block, true local sources in A(n)×2×2 are:
 - p0=0 or2 OWN full tangents,
 - p=2t−p0 B-direction 2D partial spaces from other B blocks in same selected C block, each A×C pure vector tensored B(2),
 - q_j C-direction 2D partial spaces from foreign C blocks assigned to this B block, each A×B pure vector tensored C(2).
These counts exact, local generic rank can be shown separately for each B block on same prescribed partition of labels.

### Local own0

p=2t even. Assign p B-partial planes to t distinct A coordinate slices, two per slice, with independent C factor vectors so each such slice full 4D (B(2)⊗span C pair). Other n−t A slices each accommodate two C-partial planes with independent B vectors. Thus all p+q partial columns independent if q≤2(n−t)=2n−2t, and full local ambient if q≥that (use subset, extras harmless). No mixed-plane generic assumption.

### Local own2

Choose the two actual full points with A vectors e0,e1 independent coordinate slices, binary projections opposite coordinate products g0=b0⊗c0, g1=b1⊗c1. At A slice0, own B,C tangent binary dim3 plus other owner's A-direction g1 (different both coords) give independent full4. Similarly slice1. At every other A slice, true A derivative contributions g0,g1 independent 2D. A single B-partial plane B⊗c with both entries c0,c1 nonzero projects isomorphically onto quotient by span(g0,g1), since its two off-diagonal coefficients independent; likewise a C-partial plane b⊗C with both b entries nonzero. Assign p+q partials one per remaining n−2 A slices. Since p=2t−2≤n−2, all sources independent if q≤n−2t, full ambient if q≥n−2t (choose enough, extras harmless). Own full tangent count 2(n+2) plus 2(p+q), exactly local expected. No two-factor matrix defective tangent pitfall; explicit projected planes.

### Distribution and common opens

Total local capacity/need for foreign C partial count q_j across m/2 B blocks is
 t(n−2t)+(m/2−t)(2n−2t)=nm−(m+n)t.
If t=floor x, (l−2)t≤that, allocate nonnegative q_j at most capacities; if t=ceil x, ≥that, allocate at least needs (arbitrary extra in any block). Elementary integer allocation. For chosen partition, each local B-cell independence/fullness demonstrated by actual A coordinates and binary endpoints of its own/foreign labels (free in that cell's needed factor slots). Convenient choices need not coincide between B cells: local rank minors nonempty open in SAME fixed B and C partition parameter space, finite intersection gives all local ranks simultaneously. Thus selected C block rank property witnessed. For different selected C blocks the convenient B-specialization/foreign distributions may differ; each establishes a nonempty open in SAME original fixed C-block mark parameter space with all A,B free. Intersect C-block opens. Actual derivative decomposes across C blocks and corresponding local B subcells as explained. Hence overall r=l floor x has all tangent columns independent, and r=l ceil x spans ambient. (t=0 column empty trivial.) This is exact both-side bound.

For arbitrary sorted integer dims n,m,l≥2, round ALL down/up to nearest even vectors a^- and a^+ respectively (order preserved, smallest≥2). Compute lower
 L_3= l^- floor(n^- m^-/(n^-+m^-+l^-−2))
and upper
 U_3= l^+ ceil(n^+ m^+/(n^++m^++l^+−2)).
Then all ranks≤L_3 expected independent by actual sub monotonic enlargement (proof in heterogeneous sandwich note), all ≥U_3 full by super monotonic factor projection. This avoids parity cases, no conjecture.

## 2. Inductive explicit far bounds for all m≥4

Let base of m−1 factors ambient N, chart S, known lower bound L_base for independence, last affine d. Define
 L_m = max(0, min(d L_base, floor(d(N−S)/(S+d)))).
For r≤L_m, partition r generic base pure marks into d last basis groups with sizes floor/ceil(r/d). Each own group t≤L_base, base full affine tangents independent; foreign simple pure lines from other groups generic independent up to ambient. Expected cell rank min(N,r+tS) (own t tangents include t radials; other r−t pure lines). Since
 r+tS ≤ r+S ceil(r/d) ≤ r(S+d)/d+S ≤N,
 all cells independent, actual total full expected column rank. Common open across finite groups. This is standard basis grouping with exact sufficient arithmetic.

Super side define
 U_m = min(N, max(0, ceil(d(N+2S)/(S+d)), N−S L_base)).
If r≥N, generic base pure span N and all last-axis fibers fill Nd. Otherwise r≥U_m implies both inequalities inside max (unless U_m=N then already done). Set t=ceil((N−r)/S)>0. Then t≤L_base from r≥N−S L_base. Also
 r/d−(N−r)/S ≥2
 by r≥d(N+2S)/(S+d), so floor(r/d)≥ceil((N−r)/S)=t. Balance r pure marks into d basis groups, each at least t. In each select t own full tangent marks (base independent), and include all other r−t pure lines (even own unselected tangent's radial; those contributions genuine). Generic rank min(N,r+t S)=N by t definition. Therefore every last slice full, actual super rank. No base super input needed. These L_m,U_m valid for arbitrary dimensions≥2 with preceding lower recursively from 3-factor proof; not exact nearcritical.

## 3. Far bounds asymptotically exact for arbitrary fixed positive aspect ratios

Let all m affine sizes scale a_i(n)=α_i n+O(1), fixed α_i>0, m fixed, n→∞ through integers; sorted if desired. Expected x_m=product/[1+Σ(a_i−1)]. For m3, rounding dims by≤1 changes leading coefficient negligibly, floor/ceil error in x local multiplied by l=O(n) while x_m order n². Thus both L_3/x_3,U_3/x_3→1, limits of explicit formulas.

Induct m≥4. Base expected x_{m−1}=N/(S+1), last d∼positive n, base S∼positive n, N order n^{m−1}. By previous lower bound L_base /[N/(S+1)]→1. In lower formula
 (d L_base)/x_m = [L_base/(N/(S+1))]·[(S+d)/(S+1)] → 1+positive α_last/(sum others)>1,
 while floor(d(N−S)/(S+d))/x_m→1 as S/N→0. Thus L_m/x_m→1. Upper first term ceil(d(N+2S)/(S+d))/x_m→1, second N−S L_base=o(N) because S L_base/N→1, hence divided by x_m=Θ(N) tends0. Cap N/x_m=(S+d)/d>1 constant limit, so U_m/x_m→1. Therefore for any fixed ε>0, all sufficiently large scale sizes along arbitrary fixed positive aspect ratios have expected rank at every r≤(1−ε)x_m (column independence) and every r≥(1+ε)x_m (ambient span). This is actual explicit bound recursion and limit, not inferred from generic rank upper alone. Does not close vanishing relative critical gap, and possible prior asymptotic proof should be compared.

## 4. Remove near-ratio restriction for perfect equal-rounding heterogeneous families

Use AOP-Deeply-Balanced-Perfect-NearEqual-Relaxed-Triple.md relaxed triple/equal matching. Choose ANY m≥3, fixed odd positive integer slopes α_1,...,α_m, P=product,A=sum. Choose odd positive integer c>A/2 with c≠A (no near-equal restriction). For odd n divisible c increasing,
 N=P n^m, S=A n−m even,
 T=P n^{m−1}/c odd,
 d=(2c−A)n+m even positive,
 k=(T−1)/2, r=T d/2 perfect,
 q=T S/2=k S+S/2.
Last slope 2c−A>0 arbitrary; if c>A then last slope exceeds base sum but still balanced in product sense for large n, d≪N. Base expected x=N/(S+1)∼(P/A)n^{m−1}. Rank k+1∼(P/(2c))n^{m−1} so ratio A/(2c)<1 positive far epsilon; by §3 base actual k+1 tangent independent for all sufficiently large n. Rank 2k∼(P/c)n^{m−1} ratio A/c≠1. If c<A it is far SUPER and actual base spans; if c>A it is far SUB and actual independent (still expected min needed for pair sums). Thus no close slope sandwich needed. Can use explicit L_m,U_m inequalities from §§1–2 at any particular n instead of unspecified asymptotic. 

Relaxed triple criterion at perfect r needs r≥max(T,B), B=min_i a_i+N/min_i a_i−2 order n^{m−1}; r∼positive n^m, d∼positive n, so eventually. Initial A+B direct condition S+2T≤T d also eventually since T d order n^m dominates S and2T. Exact pair expected ranks from above, initial triple0, pure quotient UFD stall budget. Equal σ=S/2 high/low groups d/2 each, single-edge full square (relaxed lemma), disjoint actual last-motion matching, finite Schur full N d. Thus complete all-secant perfect formats (α_1 n,...,α_m n,(2c−A)n+m) for all sufficiently large odd n divisible c, ANY fixed odd slopes and odd c>A/2,c≠A. These families include widely heterogeneous arbitrary fixed aspect ratios approximated by scaling/selecting odd slopes and c, rather than close ratio bound. They remain perfect equal-rounding subfamilies; no arbitrary n, nonperfect, or unequal rounding conclusion. c=A excluded because 2k near base critical, not covered far recursion.
