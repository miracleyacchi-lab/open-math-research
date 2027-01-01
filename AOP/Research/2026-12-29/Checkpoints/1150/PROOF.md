# All-binary linear-length code, arbitrary residue Gale groups, and contiguous true critical bands

2027-01-01 JST. Extends actual binary nearalternating code and weighted role bucket construction SHA9898669425334243b94ced9ddc2d8be24e0861a0de3f256e0a519394574809a7. New proof removes even owner and divisibility restrictions within explicit gates by deterministic code and lower/upper leftover buckets. No mathematical rank computed numerically, no Lean or universal AOP. Independent review required.

## 1. Deterministic O(m) actual binary center code (all but m5 odd)

Core all-binary with k actual factors of width2, G=k, P=2^k. Choose m owner count, either even m≥4 or odd m≥7. Require k≥8m. For each cyclic edge e=(j,j+1), two binary colorings of owner cycle are specified by their sets of equality edges, flipping on all other edges. In even m choose patterns
    E_fwd={e,e+2},   E_back={e,e−2}
(index cycle edges). In odd m≥7 choose
    E_single={e},   E_triple={e,e+2,e−2}.
Each is a matching of edges (m≥4 even; odd m≥7 ensures e±2 not adjacent to each other: cyclic distance min(4,m−4)≥3). Each has cardinality of same parity as m, hence even number of flips and consistent cyclic binary coloring. Repeat each pattern on exactly FOUR distinct actual axes. Total 8m dedicated axes. For even m all remaining k−8m axes fully alternating, equality set empty. For odd m distribute remaining axes as singleton patterns {e}, as evenly over all m edges as possible. Every axis still equality matching and parity consistent. 

For any edge e and third vertex h, along cyclic path from endpoint j+1 away from e to h distance d∈[1,m−2], set endpoints of e shared bit0 (or 1; comparison invariant). Want odd number flips on path. For even m:
- if d even≥2, E_fwd includes e+2 inside path, one nonflip, so d−1 flips odd;
- if d odd≤m−3, E_back includes e−2 outside path (path edges e+1,...,e+d), no path nonflip, so d flips odd.
For odd m:
- if d odd, E_single no path nonflip, d odd;
- if d even≤m−3, E_triple includes e+2 inside and e−2 outside, exactly one path nonflip, odd flips.
Each of these successful patterns repeats four axes, thus every edge/third pair has ≥4 axes with equal endpoints and opposite third symbol. Pairwise distance≥4: for any pair p_i,p_h choose edge incident i whose other endpoint not h (m≥4), invoke those four axes. Radius1 balls disjoint. On every axis equality edge matching. In the dedicated inventory, any given edge e appears as equality only in its own two patterns plus two other patterns centered at e±2, each repeated four, count ≤16 (including m4 e+2=e−2 patterns counted with multiplicity; total still16). Thus equality count per edge is ≤
    H=16                       if even m,
    H=16+ceil((k−8m)/m)       if odd m≥7.
This is entirely explicit actual binary code, no probabilistic existence. (m=3 could use four singleton patterns per edge plus balanced singleton extra, but unused below; m5 excluded from this gate because triple patterns not matching.) m may grow linearly with k subject to the ensuing role-size bounds. All axes physical dimension2.

## 2. Arbitrary last block c, no divisibility, both floor and ceil quotient dimensions

Choose 2≤c≤m, define K=floor(k/c), R=k−cK. Require
    K ≥ max(2,H),       k ≥ 2H+3R.                   (A)
Let core radial n=P−D generic labels, n≥m. Prove for any prescribed m ordinary labels projected into an actual c-dimensional last block, true rank min(mk,cD) for every D≥0 (n≤P). This removes c|k and m parity conditions of the earlier binary perfect-role theorem (within §1/A).

First choose for each owner a list of R leftover axes (one arm per axis), all FLEXIBLE (flip on both adjacent owner edges), with leftover axis sets of successive owners disjoint. Since each adjacent edge has ≤H equal positions, each owner has at least k−2H flexible axes. Assign owner sets sequentially around cycle, forbidding already assigned adjacent owners' sets (at most two neighbors, each R axes), then select R distinct axes from remainder; possible by k−2H≥3R. At end every neighbor pair disjoint by construction, and no forced equality-axis arms removed. Remaining cK ordinary arms per owner can split into c role lists of size K as in previous theorem: equal on left edge forced into first role, equal on right edge into last role, disjoint because matching; each count≤H≤K, all remaining flexible fill slots. Across all m cyclic consecutive c-owner windows use role lists once, and match adjacent pools along each window with unequal axes. Since allbinary every axis occurs at most once per pool and K≥2, Hall holds (a same-axis singleton on left allowed all but ≤1 right row; ≥2 distinct axes subset has all right neighbors). This gives mK base buckets of size exactly c, true successive code edges, all m cK non-leftover arms used.

If R=0, base alone gives D_*=mK=mk/c perfect, previous proof. If R>0, arrange leftover mR arms as owner-cyclic stream R rounds, each owner in each round one remaining distinct chosen axis in arbitrary order. Every adjacency is successive code pair, both arms flexible, their axes distinct because neighboring leftover lists disjoint. Divide into:
- D_ex^+=ceil(mR/c) balanced buckets (sizes floor/ceil(mR/D_ex^+)), each size≤c, and ≤m.
- separately D_ex^−=floor(mR/c) balanced buckets, each size≥c and ≤m. Indeed m≥c, so D_ex^−≥R≥1 and ceil(mR/D_ex^−)≤m.
Consecutive bucket intervals length≤m have distinct owners and all adjacent pair links geometrically valid. Combined with base, at D_+=mK+D_ex^+=ceil(mk/c) all buckets size≤c, hence true projected raw independence mk. At D_−=mK+D_ex^−=floor(mk/c) all buckets size≥c, hence true projected full. Actual pure relation construction from earlier proof uses each path edge's neighboring owners differing at both replacement axes (all used arms flip their edges), third separation, and distinct axes. It applies with pairwise actual center distance≥4 of §1. Exactly mk−D_± pure projected relation labels with tree independent limits, all P−mk other coordinate labels including m centers are radial; total n_±=P−D_± independent at actual finite small perturbation. Existence P≥m(k+1) from disjoint tangent balls, so n_±≥m. True full-spark last labels give rank Σ min(c,bucket size), equals required respectively. Actual quotient minor and rank-open as earlier.

For any D>D_+, delete true radial labels other than centers to n=P−D≥m, preserving raw projected independence by quotient surjection back to old; any D<D_− add independent true pure radial labels to n to preserve full. If D_+=D_−, both true. Thus all integer D exact. Generic property open in actual common radial+last label product; groups on any prescribed subsets simultaneously via intersection as before. No other aux geometry assumed. Conditions A and code counts suffice only, failure not defect.

## 3. c=1 groups, arbitrary m≤k/3, no code matching needed

For any m≥1 with 3m≤k choose actual binary centers using disjoint triples of positions each all1 for its owner and all0 otherwise. Two centers distance6 (one center trivial), radius1 tangent balls disjoint. Thus P≥m(k+1). For D≥mk choose n=P−D coordinate radial labels including m centers and enough rows outside their tangent balls; all mk arms independent, single nonzero last scalar per owner, expected. For D<mk include all P−mk coordinate rows outside arm sets (including centers), then add exactly mk−D literal arm coordinate rows as scalar radial labels; remaining D arm rows span core quotient. True expected full. All n≥m integer D covered (D=0 also). This is a genuine actual c=1 group theorem, not generic Hamming sweep or min-width restriction. 

## 4. Entire adjacent radial rows and true continuous last-width bands with ALL retained axes binary

Let q≥1024 integer and choose 6≤p≤floor(q/128) (nonempty because q≥1024). Set number of actual binary core factors k=q(q+1), G=k, P=2^k. Put
    D0=p k+q+1,  D1=D0−1=p k+q,
    n0=P−D0, n1=P−D1.
Then D0/k=(p q+1)/q, D1/k=(p(q+1)+1)/(q+1), reduced. Write these two ratios m_i/c_i (m_i>c_i, c_i in {q,q+1}), m_i≤k/128+1. For either fixed radial count n=n_i and D=D_i, prove **all actual marked t ordinary plus w genuine last-axis auxiliaries, t+w=n, any last width C≥1, no other axes aux, expected exact rank**.

Lower case t k≤ C D: write t=a m_i+s, 0≤s<m_i. Use a groups (m_i,c_i), if s>0 one group (s, ceil(s c_i/m_i)), with unused last dimensions permitted; as earlier sum last dims exactly ceil(t k/D)≤C, every group lower/equal. For upper t k≥C D first target last dimension C0=floor(t k/D)≥C. If s=0 use a groups (m_i,c_i). If s>0 and b=floor(s c_i/m_i)≥1 use one extra group(s,b). If s>0,b=0 then a≥1 (C0≥1), absorb s into one existing group (m_i+s,c_i), other groups unchanged. Every group upper/equal, at C0 full, project true marks to any smaller C as in earlier Farey proof. These groups invoke §2 or §3 according c. Need check literal integer bounds for EVERY group, including small remainder; verified below, no missing parity:

Any group has owner count m≤2m_i−1≤k/64+1 and last width c≤q+1. If c=1, m≤k/64+1 ≤k/3, so §3. If c≥2, then m≥7. Indeed main/absorbed group m≥p q+1≥7. In lower remainder with ceil(s c_i/m_i)≥2 one has s>m_i/c_i>p≥6, hence s≥7. In upper remainder with floor≥2 even stronger. For lower remainder c=ceil(m c_i/m_i)≤m/p+1, and m>p implies m/c≥p m/(m+p)>p/2≥3. Other groups m/c≥m_i/c_i>p≥6. Thus all c≥2 have m≥7 (no odd5 issue) and c≤m/3. Code §1 valid since every m≥7 allowed parity and k≥8m (m≤k/64+1, k huge). In such groups k/m≥63, K=floor(k/c)≥3 k/m−1. Even H=16; odd H=16+ceil((k−8m)/m)=8+ceil(k/m)≤9+k/m. Thus K≥max(2,H). Also in odd case H≤9+k/7 and even H≤16, so 2H+3R≤max(32,18+2k/7)+3q≤k for q≥1024, because R<c≤q+1 ⇒R≤q. Condition (A) proved uniformly. Group m≤t≤n whenever present. Hence exact projected rank in a shared actual radial product by §2/3 and same-sign grouping. No unverified finite exceptions or c-divisibility/odd remainder outside gate.

Consequently for every INTEGER C in
    [ ceil(n0 k/D0), floor(n1 k/D1) ],
the ordinary ALL RANKS of actual Segre with k binary factors and one actual C-factor attain expected. Exact n0,n1 are the true adjacent floor/ceil or endpoint perfect as usual; generic actual raw/full via above. Interval nonempty and C≥2: D0≤(q+1)k=q(q+1)^2, P=2^k≫(q+1)^4; specifically 2^k≥(q+1)^4 for q≥1024 (e.g. 2^q≥q+1, and k≥4q), n0>0, interval length kP/(D0 D1)≥P/((p+1)^2 k)≥(q+1)/q>1. Lower endpoint ≥P/(q+1)−k≥(q+1)^3−q(q+1)>2. This yields broad infinite ordinary all-rank families with **every retained core factor vector width 2**, arbitrary large order, p growing like sqrt(k)/128 so C/P decays (not simply original near-unbalanced threshold). It does not solve fully binary C=2 for arbitrary order, nor arbitrary C outside the certified band, nor arbitrary low fixed order. Core shape allbinary as explicit, no generic full conjecture extrapolation.
