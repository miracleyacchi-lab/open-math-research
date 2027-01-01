# Independent mathematical audit: effective finite near-balanced envelope

Reviewed 2027-01-01 04:21 UTC. Fixed manuscript SHA-256 a6d4ea38d9d48ba436102badf7d2940ab80cc2f7a2a2c925222253645d6e943c.

**Verdict:** PASS as an explicit sufficient finite envelope for 7<=a<=160, a<=b<=c<2b, consuming the already accepted PAPER geometry and separate pinned PAPER ceilings exactly as stated. Not an independent new full-chain reproof of those ceilings; not an exhaustive list of unresolved points, Lean result, AOP completion or proposal to scan this enormous box.

## Immutable dependency direct readback

Independently fetched the fixed Git blobs by SHA from miracleyacchi-lab/open-math-research:
- CP0586 eventual fixed-min all-aspect statement 41e7a1851d9b03364137c3b625a583d71dac9850.
- V3 arithmetic 9f4213bf812dade0e982f526270ee91a36e7f763 and CP0105 wide exact audit 637bedafc40f5a6efff17cf423be7d04efc374aa.
- Odd dual-arrow actual parent 129f32d240a4c7d54768c5340930eab958e6b0f5 and no-per-chain-loss addendum cd34c84100791249e38c41825e467f036e9d4dbc.
- CP0478 actual bounded-h bulk/tail proof 7318b82cb5b7da7d8443530bd1431e0129517362, especially §§3–8.
- Even square lower e971c94ed7e1fd5f95e689c01aae04ce84f62313; odd even-width ceiling 4c9524d51edf4c4de026d5c4d59d3904a977b8fb; odd-width lower/upper 7fb5187cdf9c73e175a105394c966d6bbaf1df62; separate a7 case d4957740d131cd8db92d83de45a2495a6408e751. Their stated donor counts/gates are as consumed.
- Separate strict ceiling at c417bef05942554261e183926dcbf85f7bf0e59d and all-even square mathematical upper at 5a81d4f1c6a49d73b5668778cf39a07e58fdc14a, both original scope and explicit PAPER caveats verified. Their dependency chains are not re-audited here.

## Short, wide, square and adjacent criticals

For a>=7,b>=a, c<2b is strictly below (a−1)(b−1). V3 real rank identity at τ=L−c: difference aτ(2P−τ)/(4D) above the quarter-grid baseline is nonnegative and less than 1/4 when D>aP². D>=2b+P gives the stated B_short. Addition cannot cross the next integer, and τ=0 is exact. This invokes V3 actual lower; upper is the separate strict prior mathematical theorem and not square. CP0105 audit explicitly gives a>=7,b>=400a,t>=26,c<2b. Gap q=1..25 has positive correction below its quarter-grid baseline, strictly less than 1/4 past B_pl; floor equals the largest integer strictly below that baseline, including integral baseline. The b>=P+q+1 condition ensures squared wedge restriction.

For even square, b+s−1>s(s−1)^2 gives the literal lower plateau in the actual paired-strip proof; all-even square upper is separately inherited. For odd squares, F_b=s²−1/4−aP²/[4(2b+P)], with subtraction in [0,1/4) at B_short. Even width baseline am−F_b and odd width baseline am+s+1/2−F_b give the two stated floors and ceilings. Actual source receiver b0=s or s+1 determined by parity, even/odd width separately, upper requires at most a b0² donors of width two. B_sq>=s+1+2a(s+1)^2 ensures integer donor count (b−b0)/2 >= a b0² on every parity. Odd-width a7 separate source explicitly requires 63 donors at b0=3 and critical plateau; no reliance on the a>=9 polynomial argument for this missing case. Both adjacent criticals imply all ranks only under these inherited ceilings, with perfect case falling into equal floor/ceil. Exact c=2b excluded.

## Odd q fixed: arithmetic and selected-label/moment capacity

Direct substitution of p4 = positive residue distance for each b parity yields integer f=(aq−p4)/2>0, correct oriented h,K,E,w,C and e0=T+p4. The two-pole source requires K>Af, w>=K, E>0, n>=3, D_j>=2, and exact selected-label/moment schedule. All are supplied. Δ=e0E−hT and Δ>=e0T give ceil(h/e0)T<=E. Thus D_j<=floor(E/C)=minimum balanced chain length; remaining coefficients each nonnegative and sum E−D_j C>=D_j F. With ell=D_j(n+1)>=C, P ell=D_j F; total disjoint adjacent pairs >=(P ell−C)/2 >= (n−1)ell. This is precisely the addendum's improved pair + singleton capacity and avoids using its old unnecessary per-chain rounding penalty. The prior selected-label dominance only prescribes q_sel<=K labels, and the proved bound q_sel<=3aE/T+3n<=3K/P<K (T>=aP, P>=5) holds; no generic prescription for unselected labels. Groups of size 2/3 feasible for all e0>=2. Affine threshold expressions drop only nonnegative terms, ensuring these inequalities for all later same-parity b, not only sampled b. The actual previous low and high rank construction is consumed with exactly these counts.

## Even q fixed: explicit CP0478 reserve/Hall schedule

Use n=A>=4, d=n−2, h=ceil(nq/2)−1>=1, E=nq−h>=1, fixed K=nP+E, w=b−beta,z=b−h. These are actual floor arithmetic, Δ=zE−h(w+F)>=0. CP0478 source permits exactly its floor-bounded-h setup with low packet size [2,3] since ceil((n−1)/(d+1))=1. Its floor(z/2) packets (one size3 if odd) are sufficient. B thresholds ensure Q_bulk=floor(w/E)−T0>=Qmin, T0 E<=w_tail<(T0+1)E=W, N_tail=ceil[h(w_tail+F)/E]<=N, N_tail>=hF. The total h Q_bulk+N_tail<=z follows directly by integer ceiling from Δ>=0. Listing bulk donors by packet and assigning cyclic cluster indices gives h different-packet donors per cluster as packet size<=3<Q_bulk. There is room for N_tail distinct tail packets.

The explicit finite preallocation bounds genuinely imply the CP0478 §4 schedule:
1. There are enough distinct non-tail packets for all w_tail<=W ordinary tail reserve labels.
2. At most 3N clusters have a bulk donor in any tail packet; at most (n−1)N nondedicated own labels require distinct preassigned clusters. Qmin>3N+(n−1)N leaves enough eligible clusters. Dedicated tail packets have no reserve; chosen tail donors lie in distinct packets.
3. Each of at most 3N touched clusters needs E fresh labels in packets outside all tail, its own h donor packets, and previously used packets. Pmin>=N+W+3NE+h+1 provides ample room; earlier special own-root allocations lie in already excluded tail packets. All these are actual nonprivate labels, one per cluster in any packet.
4. Total non-tail capacity at least (n−1)z−Cap N>w by the explicit b inequality, even subtracting every tail packet as a stronger bound. Earlier assigned legal labels reduce both total available capacity and required reserve count equally. For remaining cluster-flow, each packet capacity<=Cap=3(n−1), and at most 3+PRE clusters forbidden (up to three physical packet donors plus at most PRE preassigned cluster incidences). For any cluster subset of size >=S0=Cap+3+PRE, each available packet has at least Cap incident admissible cluster edges, so its whole capacity is usable for the cut. For smaller subsets, exclude all tail packets (<=N), previously used packets (<=PRE) and own donor packets (<=h S0). The second Pmin bound guarantees more than E S0 clean positive-capacity packets. They are each admissible to every cluster in this subset, so their one-edge contributions alone meet its <=E|S| demand. This proves all exact integral capacity cut inequalities without an eventual-width appeal. It does not assume arbitrary repeated use of a physical packet or root.

The source §6 color count uses m0=floor(N_tail/h)>=T0 and w_tail<W so C_tail<=E+1. K−(d+1)>=E+1 because nP>=d+2, permitting disjoint literal axes. Each color demand h ell<=N_tail; total capacities N_tail E−hF>=h w_tail, correct including E=1. Complete bipartite donor-color Hall then gives exact assignments (small color subsets fit every donor's E−1 capacity, large subsets use total). The earlier reserves are disjoint from the tails exactly required for source localization/low rank. Last threshold yields c>=2K and r−w=(n−1)b+h+beta >=(2d+2)K, precisely the distinct reserve coordinate Grassmann-quotient condition in CP0478 §8. Thus its formerly eventual count arguments have explicit finite margins; no new numerical tangent rank or replacement of physical geometry by arithmetic.

## Independent exact replay and statement limit

Source SHA256SUMS 5/5 verified. Independently executed the original Node BigInt verifier in all three output modes without rewriting the source, exit 0. All 5,775 parity-gap cases passed; three complete output SHA-256 values agree:
- summary.json: 23154332cd245cf10b8f7ca65d187c2bd3d15417b74208b9ae7b877d3428150d
- thresholds.tsv: 75082a0abdb9b8e5e344c5e1a48488dc491ff6cd32ca9659372401265cf27409
- details.tsv: 04dcc6dcdf48887012e7bfa1f93af3127c66c96c19189df6634d5ef21c382aae

Largest bound a=160, B_near=157915943726283. All positive-width monotonic threshold inequalities and bounded Euclidean remainders are analytically valid beyond the checked starting values. These enormous sufficient widths confine only the formerly eventually-covered near-balanced wedge to an explicit containing finite envelope. Other earlier exact gates can remove much of that envelope; neither its size nor its complement is a count of solved points or a completion rate. c>=2b remains the separate historical eventual result without new effective B. No source modified; no closure, Lean or official acceptance claimed.
