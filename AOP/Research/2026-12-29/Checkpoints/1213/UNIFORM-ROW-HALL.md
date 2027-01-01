# Uniform actual all-rank four-factor near-balanced nonperfect family, every a>=36

2027-01-01. New deterministic symbolic integer argument closing the remaining complete routing condition. Consumes the accepted actual geometry of CP1192 (upper protected line routing), our actual symbolic lower deletion consumer PROOF.md SHA417acd1a1cde35cfa15ec7c936f2965895d943b8b01d4c3539dc684c492622d3 and immutable RESERVED-ENDPOINT.md SHAee89dd817941adc6a2a3ea6987bf3ff01eaa4f2b9349389e3b7060607d78945b, plus UNIFORM-SINGLETONS.md SHA52b3f1a7bbb034e2b978284895c0804839d84838af62d68e53c4eeb8497d9755 and COLUMN-HALL.md SHA7346b1deb8b627448006e039b3f0a546bcff051bd93a26774edf2b3b19b04faa. Requires independent audit of these new consumer proofs and the present Hall argument. No numerical tensor computations, finite width sweep or assumption of generic rank alignment.

## 1. Exact statement

For every integer a>=36, actual ordinary secant rank is expected for ALL ranks in the four-factor format
 (14a+4,16a+6,12a+4,14a+6) = (2J,2F,2B,C),
 J=7a+2,F=8a+3,B=6a+2,C=2J+2.
Here r=2a+1 (h1 fibers), S=8J+1, true ambient N=8J F B C, actual upper R=(C F-r)B, R S−N=B with 0<B<S; literal lower R-1. This is a genuinely nonperfect infinite family with all four dimensions comparable. It is not arbitrary prescribed formats, not all smaller a, not universal AOP or Lean.

Why enough: UNIFORM-SINGLETONS fixes all singleton pairs and a common deleted f=0 high donor in one line. Each other line's unused donor is in that same f, adjacent to aligned low target and with an eligible color. Therefore ANY complete-pair routing extending that deterministic singleton allocation gives actual upper and actual lower by the protected-row lower consumer (including possible reserved target crossing deletion). COLUMN-HALL reduces existence of complete routing for all lines to the explicit row-only colored cross-column assignment condition. We now PROVE that row assignment exists for every a>=36, no search.

## 2. Exact row transportation network

Fix any one line b. Triple column j=b has 3 actual high h1 donors in fibers 0,1,2. Others have 2 highs. Use deterministic singleton allocation of UNIFORM-SINGLETONS: at most z_j<=2 singleton target cells in nontriple column j, at most one of them h2 (h2 target columns distinct), z_b=1. In each fiber at most one nontriple singleton target (h1 chosen cross target or h2 target; a possible h1 extra triple target is irrelevant to nontriple columns). Keep common unused donor and chosen eligible break color.

In ordinary nontriple columns export EXACTLY all compulsory source colors, as in COLUMN-HALL. Each high donor's number is a or a+1 (a+1 forced2 colors minus own if applicable), so total E_j in [2a,2a+2]. In triple col choose physical export counts 5a,5a+1,5a+1 for the three distinct donors (sum 15a+2), any order. For each select distinct genuine color slots including all its compulsory colors and excluding its own and broken. Feasible since compulsory count<=a+1, original complete slot quota J−3=7a−1>=5a+1, and number available slots J−2. All selected slots are literal donor-color identities. We impose no other compulsory choice on triple optional colors. Their remaining complete quota will be handled by the column Hall consumer.

No row transfer into the triple column. For every nontriple column j set its import count
 I_j = E_j + 4 - I(j<B) - z_j
in [2a+1,2a+6]. Exact prior column balance gives total import count equals number of all selected export slots (the triple column condition is 15a+2+(-15a-2)=0). Let M=J−1=7a+1 be number of nontriple target columns, F=8a+3 actual fibers. We seek a row-only assignment using AT MOST ONE imported complete pair per low target cell. This stronger condition suffices (any such cell must have positive remaining low quota); optional later same-column moves fill remaining quota.

Use a finite network:
- one source node per selected donor-color export slot, capacity1;
- one cell node for each low positive-quota actual cell (f,j) of a nontriple column, capacity1 towards its column;
- a slot from high donor in fiber f, color t can connect only to such a cell in the same physical f with eligible t and not that cell's already used singleton target color;
- each column accepts exactly I_j imports.

Every such move differs in only j from its high source because recipient is low, not that source. Color uniqueness automatically holds for this row transport since at most one import per cell, distinct source colors per donor, singleton already excluded. After transport, all compulsory colors indeed exported, triple count exact, remaining source and target totals balanced columnwise. Thus all conditions of COLUMN-HALL follow.

By integral finite max-flow/min-cut, to supply every selected slot it is sufficient and necessary that every subset X of slots satisfies
   |X| <= sum_(j!=b) min(I_j, n_j(X)),             (H)
where n_j(X) is the number of distinct cell nodes in column j neighboring at least one slot of X. Indeed in a finite cut any source-side slot forces all its neighbor cell nodes onto the source side (give the slot→cell edge capacity larger than total supply); for each column, minimizing over its side yields the smaller of its I_j sink capacity and its number of neighbor cell capacity-one edges. Conversely these cuts exhaust potential insufficiency. All capacities are integers, so a feasible integral transport exists. This is not a fractional-label arrangement.

We prove (H) uniformly below.

## 3. A precise bound on missing columns from one active fiber

A cell in a nontriple column is blocked for ALL row slots if at high donor or low quota became zero after singleton. In each fiber at most two nontriple high cells and at most one singleton can cause zero quota; every nontriple low had positive original quota (h1>=3, h2>=1). Thus at most THREE blocked columns per fiber. In any given fiber at most one nontriple singleton target: removing its column from consideration covers its extra prohibition on its singleton color. Hence FOUR total exceptional columns per fiber suffice before eligibility restrictions.

Write u_f=#selected slots of X in a fixed active fiber f, and let D_f be its DISTINCT colors, d_f=|D_f|>=ceil(u_f/2), because a fiber has at most two high sources and each source's selected colors distinct. For colors eligible at a column j the only forbidden colors lie in
 j+V_f mod J, V_f = {0,1,...,a} union {f mod J}.
Indeed forced2 colors correspond exactly to residues 0..a of t−j since F=J+a+1; own color is j+f. Thus away from the four exceptional columns, a cell can fail to neighbor X only if all D_f are contained in a translate j+V_f.

**Elementary translate bound.** For any nonempty D subset of Z/JZ of d distinct labels and V= {0,...,a} ∪ {f0} with J>3a, the number of j whose translate contains D is at most
  max(0,a+2−d)+2.
To prove, fix t0 in D. All j whose INTERVAL alone contains D have a unique representative j in [t0−a,t0] on an integer lift around t0; all other D also lift uniquely into [t0−a,t0+a] since J>2a. Their fixed max−min is >=d−1, so allowed j lie in [max−a,min], cardinal <=max(0,a+2−d). If f0 lies within 0..a there is no additional case. Otherwise every remaining translate must have exactly one outlier t=j+f0 belonging to D and outside j+[0,a]; that t determines j. For two distinct possible outliers t1,t2, each must lie in the other translate's interval. With d0=(t2−t1) mod J, both d0 and J−d0 belong to the linear integer interval [J−f0,J+a−f0] contained in [1,J−1], width a. Thus |2d0−J|<=a; their smaller circular distance is at least (J−a)/2 > J/3. Three distinct possible outliers are impossible since three successive ordered cyclic gaps sum J and one is <=J/3. There are at most two possible additional translates. All statements literal for this cyclic palette, no field or generic assumption.

Consequently if active fiber f contributes u_f slots, its number of missing neighbor columns (among the M nontriple columns) is at most
  e_f <= 6 + max(0,a+2−ceil(u_f/2)).              (1)
This uses the four exceptional columns and two possible outlier translations. If u_f>=1, the bound gives e_f<=a+7.

Let m=#active fibers of X and u=|X|=sum u_f. Nontriple-source fibers have u_f<=2a+2, hence their (1) ≤a+8−u_f/2. The only other fibers are the three triple donors' fibers, each u_f<=5a+1. For those (1) ≤a+8−u_f/2 + max(0,u_f/2−(a+2)). The sum of the correction for these three is at most 3*((5a+1)/2−a−2)=(9a−9)/2 <=5a. Thus total missing cell incidences across active fibers,
 sum_j (m−n_j(X)) = sum_f e_f
satisfies the upper bound
   sum_f e_f <= (a+8)m − u/2 +5a.                 (2)
Here actual e_f denotes its number of missing columns and (1) is an upper estimate, not necessarily equality. The displayed sum equality is simply counting the same missing incidences by rows and columns.

## 4. Hall for small and intermediate subsets

The empty subset passes trivially. Every active row contributes at most 5a+1 slots (the triple source maximum). If m<=2a+1, then n_j(X)<=m<=I_j for all columns. The RHS of (H) equals sum_j n_j(X)=M m−sum_f e_f. Using e_f<=a+7 from (1), this is >=(6a−6)m >=(5a+1)m>=u for a>=7. Thus all such subsets pass.

If m>2a+1, use the elementary 1-Lipschitz bound
 min(I_j,n_j) >= min(I_j,m)−(m−n_j)
                >= (2a+1)−(m−n_j).
Sum over M=7a+1 columns and apply (2) and m<=F=8a+3. Then RHS(H) is at least
 (7a+1)(2a+1)−(a+8)(8a+3)+u/2−5a
   = 6a²−63a−23+u/2.
Therefore (H) holds whenever
             u <= 12a²−126a−46.                  (3)

## 5. All larger subsets by actual fixed-column slot count

Fix any nontriple column j, and suppose n_j(X)<I_j<=2a+6 (else that column contributes full import quota). We bound u independent of m.

At most THREE physical fibers in this nontriple column have blocked cell (exactly2 highs; at most one h2 singleton target could make its low quota zero, h1 singleton never zero). These rows contribute at most 3(5a+1) selected slots. There are at most TWO singleton target cells in this column (z_j<=2); treat their rows entirely as exceptions, contributing at most 2(5a+1), overcount harmless.

For any OTHER row not neighboring j (a missing cell), each of its X slots must have color in [j,j+a] mod J or its own color j+f. For nontriple high donors, every mandatory color t can occur at most 2(a+1) times IN ALL their selected export slots: t is compulsory only in high columns j_s whose t−j_s residue is in 0..a, at most a+1 columns, and each nontriple column has exactly2 high sources. Thus the whole fixed interval of a+1 colors contributes at most 2(a+1)^2 slots from ordinary donors. Own-color exclusion for this target contributes at most TWO slots per fiber, hence at most 2F over all fibers (safe overcount). Treat all triple exports separately, at most 15a+2 slots independent of their colors. Combining these upper bounds shows selected slots in ALL missing rows for the fixed column at most
  3(5a+1)+2(5a+1)+2(a+1)^2+2F+(15a+2)
    = 2a²+60a+15.
Neighboring rows for column j number n_j<=2a+5 by our assumed deficiency. Each nontriple-source fiber contributes <=2a+2 slots. The only three extra-capacity triple fibers add at most 3(5a+1−(2a+2))<=9a extra. Thus selected slots in neighboring rows at most
  (2a+2)(2a+5)+9a = 4a²+23a+10.
So the fixed deficient column implies
               u <= 6a²+83a+25.                  (4)
If (4) is false, NO column is deficient, all min terms in (H) equal I_j, whose sum equals total selected export slots of the entire network, hence >=u. This proves (H) for all u above (4)'s bound.

For a>=36,
 (12a²−126a−46)−(6a²+83a+25)=6a²−209a−71 >=0:
 at a=36 difference=181 and thereafter increasing. Therefore conditions (3) and u>6a²+83a+25 cover EVERY slot subset X. Together with §4 small m all finite Hall cuts verified. The integral network admits the required exact row transfer. This is a uniform symbolic capacity proof, not evidence obtained by checking finite instances.

## 6. Consume the true routing and actual rank

For every actual line b, the deterministic singleton assignment, proven row transport, and COLUMN-HALL's optional column matching (valid a>=9) now provide complete literal upper routing with every compulsory source used and source/target quotas exact. All movement edges are actual across exactly one of the first/second axes; singleton and complete target colors distinct, old predicates of CP1192 unchanged. The protected-row upper proof therefore gives genuine upper R for this entire family. In every line the unused singleton source is f=0 by UNIFORM-SINGLETONS; the selected p_* in b0 is that whole original point. Every other line has aligned LOW target w=(0,b0), its unused source (0,b) is physically adjacent, and its break color is eligible at w (chosen before complete flow); if the pair was reserved (or unreserved), actual endpoint geometry of our lower consumer applies. No intermediate alternating path is needed for this uniform family. Thus actual lower R−1 independence follows by one original point's complete deletion, and both true critical ranks imply all ordinary ranks.

The assertion of all ranks is EXACT on a>=36 only, under independent acceptance of actual lower consumer and this symbolic integer proof. It introduces no new local numerical minors beyond CP1192's already accepted physical row matrices. It is not all four-factor dimensions or all a<36; already accepted smaller cases separately retained. No Lean, no general AOP conclusion.
