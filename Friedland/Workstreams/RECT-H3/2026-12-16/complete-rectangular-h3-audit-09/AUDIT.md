# RECT-H3 audit 09 — CENTERED and exact two-way cyclic transport

2026-12-16. Exact target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Frozen integration 406860f29b06ae98dba887dbedf753496ea0803d.
CENTERED.md, centered.py, centered.log, HALL_WINDOW.md and NARROW_WINDOW.md at 58927f725f961e631b70391e5c009c50cb93fe14, Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows.
SPLIT_LADDER at 1660eff1a996e3ec08a68beabc19a621409667b0, twelve-sixtyfive-and-seam-atlas. Canonical PROOF at e4a9da0519249347ba7059daf27d2121e06b2634, 2026-12-15/all-canonical-positive-budgets. No Lean changes or official submission.

## Exact transport theorem

Let n>=2, cyclic indices, and arbitrary nonnegative integer supplies S_i and demands D_i. Donor i sends S_i-y_i to recipient i+2 (demand D_i) and y_i to i+3. Put w_i=D_i-S_i. Feasible integral allocations 0<=y_i<=S_i exist iff sum w_i<=0 and

    z_i=max_{0<=h<=n-1} sum_{j=1}^h w_{i+j} <= S_i for every i.

Moreover z is the componentwise least feasible allocation. Necessity: y_i>=0 and y_i>=y_{i+1}+w_{i+1}; iterate h steps to get y_i>=z_i; sum recipient inequalities to get sum w<=0. Sufficiency: prepend w_{i+1} to a maximizing partial sum for z_{i+1}. Its length is at most n; at length n the sum is <=0, otherwise it is one of the candidates defining z_i. Thus z_i>=z_{i+1}+w_{i+1}. These are the recipient inequalities, and all coordinates are integers. Two reverse sweeps of the recurrence z_i=max(0,w_{i+1}+z_{i+1}) from zero compute this least solution when the cycle weight is nonpositive: every simple forward path is evaluated by then and longer paths cannot improve it. In the H3 notation D_i=max(0,X_{i+2}). This resolves the unrestricted scalar transport subproblem, not subset-token realizability or geometry.

For prescribed exact recipient totals Z, summing to sum S, the primitive U_i-U_{i-1}=S_i-Z_{i+2} gives all solutions y_i=U_i+lambda. The exact integral interval is max_i(-U_i)<=lambda<=min_i(S_i-U_i). The frozen midpoint is the floor of the mean of these endpoints. It maximizes minimum distance to these boundaries (up to half-integer rounding), not necessarily the physical slot margins.

## Two-list receiver bottleneck

Pad nonnegative load lists A,B to the same e slots. The optimal maximum combined load is max_j(A_j ascending + B_j descending). Proof: order A increasingly; any pair i<j with B_i<B_j can be swapped, and the new sums are bounded by the old A_j+B_j. Iterating gives antitone order. Thus the slot inequality is necessary and sufficient for these fixed lists, not necessarily for all possible masks.

## Geometric audit

For a packet with k core and q tails, d<k, q<=d, core evaluation v uses the first d other core indices j, assigned to min(j,v). Tail h uses earlier tails singly and d-h+1 core combinations. Counting incidences yields weights k+d-1-2j and d+q-1-2j in zero-based indexing and total Md. In SPLIT_LADDER section 2 the core-core divided difference has leading power -rho^(j+v-k); tail terms at core evaluations have strictly larger tau order because P>q. At tail h the earlier-tail, core and later-tail ranges have strictly increasing orders. Restricting the kernel to vanish on earlier tails leaves dimension d-h+1 and injective restriction to core coordinates. These are actual successive row limits conditional on the upstream full-pivot normalization and generic kernel chart.

Fix Y_g,Y_{g-1} at receiver g and process exterior donors g-2,g-3,...,g+1. Their successor is already fixed. For core combinations M_{i+1}>=K_g gives P_g(im Y_{i+1})=V_g generically; adding columns from im Y_{i+1} fixes F_i=P_{i+1}Y_i and its kernel coefficients while allowing arbitrary P_gY_i. Independent local coefficient lists and the actual slot capacity then give nonempty rank opens. Unreserved ordinary labels fill residual slots because D>=X and every support label belongs to the reserved whole packet. Earlier tests depend only on their own and successor data, so remain unchanged. Receiver-specific rank opens meet on the same irreducible parameter space. This checks the unguarded receiver implication; it is not a complete independent reproof of FIRST_GAP or the canonical positive-budget leaves.

## Exact replay

Scope: 25<=a<=47, a<=b<4a, 5<=t<=L-6, t(t+a+3)>2(a-7)L. Independent C++17/Boost cpp_int replay uses binary search for quadratic/canonical boundaries, exact primitive interval, first-introduction subset DP, actual decoded slot loads and the least-flow test. No floating point. Initial C++ run finished through a=46 before timeout; a=47 was completed separately. Concatenated complete records excluding incomplete a=47 lines from first run.
- total 131423 = canonical 103088 + paired 28335
- tight paired cases 998; donor packets 983129
- SHA256 of 28335 record lines: ec0e4ce8cb1faafae0b8b8ca8df1cf4b833c6ff659f453c48bafca29cf992013, identical to frozen centered.log.
- separate exhaustive test of cyclic theorem: 22464 small cases, 4784 feasible, all matched explicit enumeration and least-solution property.

The independent Python attempt timed out; not counted as full replay. NARROW_WINDOW covers complementary quadratic range through other constructions and was read but not fully replayed here. Canonical proof composes earlier leaves; no claim those leaves were independently re-proved. No new globally covered H3 range claimed. Prior auxiliary matrix replay 1547/4304 unchanged. UPPER47, remaining unbounded dependencies and 2757 auxiliary matrices remain to be audited. No third-party review or official acceptance.

Reproduce C++ replay with g++ -O3 -std=c++17 centered_independent.cpp -o centered; ./centered records; sha256sum records. Run with sufficient time, or split first-axis range (adjust final full-range assertion) and concatenate complete ranges in increasing order. The exact record digest is the receipt. 
