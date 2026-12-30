# Own residual: common unequal-advance schedule and genuine small 4-core packet rank

30 December 2026 JST. PAPER partial theorem, no Lean. This provides one exact schedule with common killed A spaces for both t-advanced and (t−1)-advanced owners, and a genuine rank theorem for isolated small (t−1)-advanced 4-core packets. It does NOT prove arbitrary combined own/exterior final rank, arbitrary large 4-core packets, or all global AOP.

## 1. Exact common-killed-space schedule for unequal owner advance counts

Original mixed local dimensions a,k,C, p≥k genuine own marks with independent last columns. As before E=(a−1)(k−1)−(p−1)≥0, t=floor(E/(k−1)), F=floor(pt/k), s=pt−kF (0≤s<k). Each full event uses k DISTINCT own columns and k−1 true mixed probes with common A factor, advancing each column by one full k−1 constraints. Previous standard cyclic schedule supplies t or t−1 advances but not necessarily common killed span. We now construct stronger common-span schedule under sufficient

    t≥1, p−s≥k, F≥2t−1, s>0.

In particular p=mk+ρ with m≥2,1≤ρ<k gives these inequalities for t≥1. Choose any prescribed underadvanced set S of s owners, complement P of p−s. First t−1 events each contain ALL S plus any k−s distinct members of P (same subset allowed each event). Thus all S have exactly t−1 advances. No later event uses S. For each owner i∈P let remaining demand d_i=t−(# appearances in these first events). Then 1≤d_i≤t. The number of remaining events F'=F−(t−1)≥t; their required total degrees Σ_i d_i equals kF' since initial total pt−s=kF and first events consume k(t−1).

Construct remaining events explicitly: concatenate each member of P repeated d_i times, assign consecutive positions cyclically to F' event indices. Because d_i≤F', no owner repeats within an event. Since total kF', each event has exactly k distinct owners. This is the required completion, no arbitrary hypergraph feasibility.

Choose fixed linear subspaces A_(t−1)⊂A_t⊂A of dimensions t−1,t. The first t−1 event A factors are generic in A_(t−1), spanning it; every later event A factor is generic in A_t. All S see exactly those first factors, so their killed span is A_(t−1). Every complete owner sees t factors, at most t−1 from first events and at least one from later unrestricted A_t factors. Their span is A_t generically (for each owner individually the dimension rank open is nonempty: choose its first factors independent in the smaller space, then fill the t-dimensional space with later ones). All such rank opens meet in the same free event-factor parameter product. Original owner A factors generic outside A_t, and all earlier true per-column projected pure-point dimension/rank opens meet jointly: for a fixed owner, its selected event factors independent, and the other original x,y factors independently generic after projection through their span and the own x_i,y_i. At every full event all k distinct own y_i independent generically; exact shared hyperplane cancellation from previous theorem applies unchanged. So the full F events are genuine k(k−1)-rank each, with the desired common killed spaces on their respective two owner groups.

If s=0, use ordinary cyclic chunks of pt positions; all owners receive t advances and we may choose all event A factors generic in a fixed A_t, providing common span as above. If t=0 no events or unequal advances. These cases need no extra inequalities. If m=1 and insufficient F', this schedule theorem does not apply; previous arbitrary cycle rank remains valid.

Write complete residual e=E−t(k−1). In the central small-residual setting a−t=m+2, p=mk+ρ, one has e=k−ρ−m. Underadvanced owners now share t−1 killed directions, quotient A has dimension m+3, actual residual e+k−1.

## 2. Actual 4-core isolated packet

Suppose a selected packet of h UNDERADVANCED own columns shares the t−1 killed directions as just described (or any physically established common t−1 directions), with a−t=m+2 and r'=ρ+m−1≤k−1, e=k−1−r'>=0. Outside actual radial original owners number p−h. Use exactly the same row-reduction witness as three-core packet: k−h virtual labels x_j⊗b_j for missing selected indices; (m−1)(k−1) outside radials killing m−1 A rows (generic hyperplane of B, own y_i supplies last direction); remaining r' actual radials on e4⊗W with Q=W^⊥ dim e+1. The A quotient dimension m+3 reduces to a genuine 4-dimensional core. Choose all selected/virtual x_i=(γ_i,γ_i t_i,0,1) lying in 3-space span(e1,e2,e4), actual γ_i=1/g_i nonzero, t_i distinct, y_i=b_i. Choose g_i distinct nonzero where used. Their normal line in that 3-space has nonzero eval e4, and the extra e3 covector is a second independent common normal.

For every selected own column i and coordinate j≠i, conormal cell has two independent scalars

    B_ij=T_i(e4,b_j),   C_ij=T_i(e3,b_j).

At i=j both zero. Remaining outside radials e4⊗W impose only the true B-row condition B_i∈Q∩{coordinate i=0}, dim e; C rows completely free offdiag, dimension k−1 per owner. Thus true packet unknown dimension h(e+k−1), exactly the expected underadvanced count. The normalized 3-core evaluation at e2 is Loewner L_ij=(g_i−g_j)/(t_j−t_i). A genuine probe with A factor e3 acts only on C, one with e2 only on B via L, and e2+e3 acts by sum of both. This reduction realizes genuine physical factors; Q any desired basis rows a_j with a_i=e_i^* selected if h≤e+1, full rank at final common rank open.

## 3. True baseline C elimination and one mixed probe

Assume h≥2. Use h−1 actual probes with A=e3 and a (h−1)×h full-spark matrix U_C of C weights on these h columns. For each selected middle coord j≤h, the h−1 offdiag C variables are killed by invertible restriction of U_C deleting column j. For j>h, h C variables map onto h−1 equations, leaving one actual scalar along the SAME full-support right null vector c spanning ker U_C. Thus these h−1 probes give k independent equations each, leaving k−h C scalars and h e B variables.

Use one genuine mixed probe A=e2+e3, weight u0∈C^h with every entry nonzero and u0·c≠0. At each virtual j>h its equation solves its C scalar uniquely as a linear function of B, since coefficient u0·c nonzero. At selected j≤h, C already zero, so the remaining equations are exactly

    Σ_{i≠j} u0_i L_ij B_ij=0.

Choose selected Q basis rows a_i=e_i^* (possible h≤e+1), and g_i distinct. For h≥2 and e≥h−1, these h equations on B variables are independent: each coordinate j gives a row supported in V_{i,j}, i≠j, and one nonzero coefficient. Therefore the mixed probe adds exactly k independent equations (k−h C solves + h B rows). After h probes total, only B variables satisfying those h selected rows remain; all C determined. Their dimension h e−h=h(e−1). In particular if e≥1 these h probes have full independent rank h k.

## 4. One final genuine B probe and sharp small-packet theorem

For h≥3 choose one further probe A=e2 with weight u1 (all entries nonzero), such that restriction of the 2×h matrix rows u0,u1 to ANY ≥2 columns has rank2. These requirements, and u0·c≠0, coexist generically. At a selected coordinate j≤h, the mixed-probe B row and this final B row now give two linearly independent rows in the h−1 coordinate-j owner variables (g_i−g_j and denom all nonzero). Different selected coordinates disjoint, so selected coefficient rank exactly 2h (consistent with h e≥2h since e≥h−1). At each virtual coordinate j>h, only final B probe contributes a constraint on B: the previous mixed probe already solved its C scalar and creates no B restriction there.

For that final B output row, varying actual virtual t_j,g_j and free Q basis row a_j gives

    (((u1_i)(g_i−g_j)/(t_j−t_i)) a_j|ker a_i)_{i≤h}

on the actual B coefficient domain ⊕ ker a_i. This family spans the whole dual by normalized pole at each selected t_i (u1_i nonzero), exactly as in audited one-probe theorem. Therefore freely choosing the k−h virtual rows one by one, they can fill rank up to min(h e, 2h+(k−h))=min(h e,k+h), starting from the 2h independent selected rows. All required row nonzero and Q-full-column-rank conditions intersect the determinant's nonempty open in these actual virtual row variables; the earlier C eliminations independent of them except ordinary physical nonzero denominators. Thus if h(e−1)≤k, the h+1 total probes saturate the whole h(e+k−1) residual.

We have proved the following exact sufficient 4-core packet gate:

    3≤h≤e+1,   0≤h(e−1)≤k.

For such an isolated packet with common t−1 prior advance space, h probes attain independent rank hk, h+1 probes attain full. These are precisely lower/upper critical counts (if h(e−1)=k, upper is also lower; if equality0, h suffices, although h≥3,e≥h−1 excludes e=1). Taking smaller subsets or extending after saturation gives expected rank min(qk,h(e+k−1)) for EVERY q≥0. This is an actual small 4-core packet theorem, not a full large arbitrary one.

For h=2, e≥1, the same construction has only one active B variable per selected coordinate, so two selected B rows together rank2, not4. Virtual B pole rows can then reach min(2e,k) (2 selected +k−2 virtual), hence saturate whenever 2e≤k. First h=2 probes still independent hk (if e=1 periodic threshold perfect and they already saturate). Thus h=2,e≥1,2e≤k is a separate exact sufficient all-q gate. Do NOT extend to 2e>k by treating duplicate selected rows independent. For h=1, every probe output lies in y_i^⊥ and rank ≤k−1, so the naive one-owner packet expected-rank claim would fail when e≥1 and first expected probe k. It must be merged/coupled with others.

## 5. Remaining full task

The schedule in §1 resolves common killed directions for complete and underadvanced owner subsets, but their counts and signed final packet rooms may be incompatible. The new small 4-core packet results are limited to the explicit h/e conditions and do not themselves close arbitrary underadvanced owner counts, especially h=1 or larger h(e−1)>k. Nor do they guarantee complete and underadvanced own packets together with exterior residual have same-sign/additive critical probe counts; genuine cross-packet transfer may still be needed. No claim of full mixed local/general AOP.
