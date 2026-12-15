# Ascending residual-deficit bounds in the odd-a branch
2026-12-15 JST. Continuation of PROOF.md and PARENT61.md. Exact paper-level necessary conditions, including finite arithmetic certificates. No unconditional upper bound on X or a, no Lean kernel check, no official H2 closure.

## 1. Setting
Use the exact odd-a H2 setting of PROOF.md: a=v2(n) odd, e=v5(n)>=41, e=4 mod 8, ordinary primes outside 2,5 occur once, and their unique supply forms two disjoint forests rooted at the prime factors of the source numerators. In particular 3 is an actual binary root, 313 an actual five root with complete subtree 313->157->79. Write every ordinary row p+1=2^h 5^w J with h>=1,w>=0, and J the product of its distinct ordinary children. All non-3 ordinary labels are 1 mod 3, so h+w is odd there. The six disjoint compulsory components are (103,13,7), (73,37,19), (487,61,31), (127), (397,199), (997,499), proved in the preceding reports.

Let X be the sum of binary five charges and Y the sum of five-side dyadic heights. Exact identities:
 R=5^X/2^Y=(1+2^-a) F2, T=2/R=(1+5^-e) F5,
 Y=floor(log2(5^X)), a=Y+H2, e=X+W5.
Here F2,F5 multiply (1+1/p) over the ordinary forests; H2 sums binary h, W5 sums five-side w. X>=1. A closed prefix means a finite set containing the complete descendant subtree of each of its vertices; forced actual roots are never consumed. All missing ordinary labels can be inserted in increasing order regardless of the magnitude of the already known compulsory labels.

## 2. Five-side next-missing-prime bound
Fix X, and a closed five-side prefix with 313 and its complete subtree, all other active component roots r_i, prefix heights H and charges W. Set A=313 prod r_i and f=2^H 5^W/A by telescoping. Put k=Y-H. If a nonempty completion exists, k>=1, f<T, and D=T/f=2^(k+1) A/5^(X+W)>1.
Let m be the least integer >=max(41,X+W) congruent to 4 mod 8. Since D has denominator dividing 5^(X+W), D>=1+5^(-m)=E. If D=E, the actual e cannot equal m: there is at least one missing row, so D=(1+5^-e) F_missing>1+5^-e. In this equality case replace m by m+8 and E accordingly. In both cases e>=m and D>E.
For P the least missing ordinary prime, at most k rows remain, giving
 D <= E (1+1/P)^k.
The inequality (1+1/P)^(-k)>=1-k/P follows by the tangent bound for the convex function (1+x)^(-k), x>=0. Rearrangement yields
 P <= k D/(D-E).
This bound is finite and entirely computable from X and the prefix. A missing row's children are a subset of currently active roots other than 313. Enumerate these subsets J, heights 1<=h<=k and nonnegative w until 2^h 5^w J-1 exceeds the bound. Skip previously forbidden/known ordinary labels, wrong mod-3 parity and small exact prime divisors. Once a row is inserted, k decreases; every possible completion is represented by ascending insertion. The resulting recursion on the five side is finite for every fixed X, without any cutoff on e or labels. At k=0 test e=X+W>=41, e=4 mod8, the necessary true-root order tests, and 2A=5^e+1. A formal composite label that passes small divisibility filters is merely an OVERCOUNT; no probable-prime acceptance is used to certify an exclusion.

## 3. Exact exclusion of X<=32
At B=10^6 use the same rational cap as PROOF.md after filtering the eligible complete tree table by all mandatory parent edges (proper descendants must have their mandatory supplier in the subtree). There are 7399 raw eligible trees and 1036 filtered trees, reflecting also both forced parent edges. Enumerate the 64 colorings, compulsory abundance lower bounds and five-side height budgets. The only survivors X=1,...,32, with (five free component roots, remaining height) are:
 X=3: ((),0).
 X=14: ((103,73,397),11), ((103,73,127),8).
 X=15: ((73,997),21).
 X=20: ((103,73,487,997),17).
 X=21: ((73,487),29).
X=3 forces e=4, contradiction. For X=14,15,20, apply Section 2 directly from the compulsory prefix. For X=21, accelerate the same complete enumeration as follows.

Enumerate the actual induced closed five forest on labels <=B. The fixed 313 tree is included, binary compulsory labels and the fixed tree are unavailable to the other components. Every maximal component is in the filtered table. Two complete trees share a vertex iff they share at least one of its descendant leaves, so pairwise disjointness of leaf masks certifies disjointness. Each necessary free five component is included using its specified leaf; a candidate containing that leaf must contain the compulsory component root. The DFS selects a component containing the first available leaf or omits this leaf if not compulsory; in the former case remove all its leaf bits. This enumerates every actual prefix.
For an available set of leaves, the product of individually maximal ascending path factors within the finite table bounds the abundance of the still-unselected components (select one child per nonleaf). With current height H the unknown labels above B contribute at most (1+1/B)^(Y-H), because at most Y-H such rows are possible. Multiply by 1+5^-41 for the source correction. Reject if the resulting upper bound cannot reach T, or if already f>=T or H>Y. At H=Y each active root must pass the necessary root-order test and exact source identity must hold. No requirement that a or e is below a computational threshold is used. Each surviving induced prefix is finished by Section 2 with next labels >B. All arithmetic is exact integers and Fractions.

Completed log:
 X=14 first ownership: 28 states, 0 terminal identities.
 X=14 second ownership: 23 states, 0 terminal identities.
 X=15: 1868 states, 0 terminal identities.
 X=20: 68 states, 0 terminal identities.
 X=21: 1746349 prefix states, 3449 surviving prefixes; 35191 completion states in total, 0 terminal identities.
Thus every odd-a solution of the assigned H2 satisfies X>=33. This is a lower bound only, not an absolute upper bound.

## 4. Binary-side next-missing-prime bound, with no bound on a
Fix X and a closed binary prefix containing actual root 3; write A for product of active roots (including 3), H,W for row height and charge, r for number of active roots other than 3, L=X-W. Necessarily L>=0. Prefix abundance f=2^H5^W/A. For a nonempty completion put
 D=R/f=5^L A/2^(Y+H), d=5^L A-2^(Y+H)>=1,
 E=1+2^(-(Y+H+1)).
The height of every missing row is positive, so a>=Y+H+1 and 1+2^-a<=E. In particular D-E=(d-1/2)/2^(Y+H)>0.

Let P be the least missing ordinary prime. Partition the missing rows into disjoint ascending paths, selecting one missing child whenever possible. Each starting row having any prefix child uses a distinct active root (not 3), so there are at most r such starts. The remaining starts have no child at all, hence are smooth leaves p=2^h5^w-1 with 0<=w<=L and p>=P. Along each path consecutive labels satisfy q_next>=2q-1, so its abundance is at most (p+1)/(p-1)=1+2/(p-1) by the geometric telescoping comparison q_i>=1+2^i(p-1). For a fixed w, over all eligible h with 2^h5^w>=P+1 the geometric reciprocal sum of 2^h5^w is <=2/(P+1). Moreover 2/(2^h5^w-2)<=2(P+1)/(P-1)/(2^h5^w). Summing over w yields an upper bound 4(L+1)/(P-1) for the sum of 2/(p-1) over all missing smooth leaves. They are distinct. The other starts contribute a sum <=2r/(P-1).
Set C0=2r+4(L+1). When P-1>C0, multiplying path factors and using prod(1+x_i)<=1/(1-sum x_i) for nonnegative x_i with sum<1 gives
 D <= E/[1-C0/(P-1)].
If P-1<=C0, the following inequality is automatic; otherwise rearrange it from the displayed bound:
 P <= 1 + C0*D/(D-E)
   = 1 + 2 C0*5^L A/(2d-1).
Thus the next missing binary ordinary prime is bounded explicitly by the known prefix and X, without an upper bound on H, total number of missing rows, or a. Enumerate the actual next row using a subset of currently active roots except 3, 0<=w<=L and h>=1, by the finite label bound. For example, the compulsory prefix in the sole surviving X=33 coloring gives A=3*73*487, H=15, W=1; the next prime is <=46083, with 15 necessary candidates passing the small-factor filter. The X=34 examples are recorded in binary_successor.log. These are necessary candidates, not all asserted prime.

## 5. Reduction of fixed-X escape to an infinite pure tail
If a were unbounded for FIXED X, at least one of the finitely many mandatory colorings would admit solutions with unbounded a. From its compulsory binary prefix, Section 4 gives finitely many next-row possibilities. A prefix with no missing row has a=Y+H fixed, so cannot itself account for unbounded a. At least one successor therefore admits unbounded a again. Inductively there is an infinite strictly ascending missing-label sequence all of whose finite prefixes admit solutions with unbounded a.
The prefix charge increases monotonically and never exceeds X. Thus from some finite index every further row has w=0, and its h is odd. This is a genuinely infinite pure ordinary forest continuation, not necessarily a single ray or a finite number of rays.

Its partial abundance tends to R. Indeed beyond the largest compulsory label let p_k be the last inserted ordinary label. All prefix vertices now have labels <=p_k. The active roots are no more numerous than the smooth leaves of this finite prefix, which number at most (X+1) floor(log2(p_k+1)) by the shape 2^h5^w-1. Hence C0 grows at most logarithmically in p_k. In any completion all remaining labels exceed p_k, so Section 4's path estimate with denominator p_k bounds the missing abundance by 1/(1-C0/p_k) once positive. For any fixed prefix in the sequence, take a->infinity in the unbounded family through that prefix: f_k<=R<=f_k/(1-C0/p_k). Since p_k->infinity, f_k->R.

Excluding all infinite pure continuations with this EXACT rational limit (and the real source-root constraints on each finite prefix) remains a sufficient route to a bound on a for fixed X. It is not done here. Nor has unbounded X been excluded: the finite-next-row bound depends on X. Finite branching is not finite depth and must never be interpreted as a bound on a.

## 6. Proof provenance and replay
Dependencies: PROOF.md, PARENT61.md, check.py and cap_color.py in this directory. Run python3 deficit_search.py and python3 binary_successor.py. Logs and SHA256 checksums accompany the report. Analytic arguments hold for arbitrary sizes; the closed interval X<=32 is an actual finite set excluded using rigorously complete search, not an extrapolation. No proof of unrestricted X/a boundedness, no new UPN, no Lean result, no complete novelty-priority audit.
Official H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
Graham ascending-path method: https://www.fq.math.ca/Scanned/27-5/graham.pdf
Previous report: https://github.com/miracleyacchi-lab/open-math-research/blob/67c44e443887f9f0e3739a64ba750a93747f496a/Erdos1052/Reports/odd-transfer-coloring-20261215/PARENT61.md
