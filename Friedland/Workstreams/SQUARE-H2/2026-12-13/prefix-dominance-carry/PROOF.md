# Prefix-dominance carry recursion, eliminating the remaining encoded schedules
Scope: SQUARE-H2, exact target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. Start 796d38c8b2e83cff9aee8939fac446ddee8af730. This is a new arithmetic algorithm and soundness/completeness lemma for the retained grouped schedule model, not a new proof of the geometric pair or triple realization. No old active sources, PC checks, or official PR changed. PR 227367 open/unmerged and mergeable=false at inspection. Definition blob from registry 9db47a73a371230a4a82175a6afa8d45ca6c8ddc (not independently refetched here).

## Exact state and packing
Let L=2m-2, D=a+L, r=ceil(am^2/D), v=m^2-r, sigma=rD-am^2, eps=av mod 2. Use cumulative dimensions b_0=0, b_i=2i+(a mod 2) for i>0, s=floor(a/2). At the interior boundary choose c in [eps,sigma] of parity eps, and N such that S=b_i v+c-LN lies in [0,L]. S is even. Endpoints (N,c,S)=(0,0,0),(r,sigma,0). Since 0<=sigma<D<2L for 8<=a<=m, the possible N across a boundary lie among at most three consecutive integers (including the S=L choice at a multiple of L). For each cap G in 2..6 compute minimal non-singleton label count P_G(t), t=S/2:
P_G(0)=0, P_G(t)=min_{2<=g<=G, binom(g,2)<=t} (g+P_G(t-binom(g,2))).
A minimizing g recursively realizes the count by actual disjoint groups; size 2 guarantees existence. For S=0 take G=1,B=0. For S>0 set B=P_G(S/2). This is an exact minimum for all groups under the cap, by induction on t; singletons can be added freely. No fixed remainder table or encoded counts necessary.

A state is (N,c,S,G,B). From a reachable predecessor x to successor y put k=N_y-N_x. Require c_x<=c_y and B_x<=k. Add k-B_x singleton labels to the incoming groups. Then the carry inequality follows by the identity
  (b_y-b_x)v+S_x-kL-S_y=c_x-c_y<=0.
The own marks telescope to r. Outgoing labels are the incoming groups of the following block. All remaining local conditions depend only on (m,r,k,G_x,G_y,B_y), not on c_x or B_x. Use the actual original EvenCountSchedule.numeric / OddCountSchedule.pairNumeric, with H=max(1,2G_y-2), scalar gate and ambient-or-exactCost. For odd first block use headNumeric with J=2G_y and ALL three original tripleRank disjuncts (including the 2(r0-m) budget), or B_y=0. Endpoints with no carry use cap 1.

## Prefix dominance theorem
For each boundary, sweep candidate successor c in increasing order. Among reachable predecessors satisfying c_x<=c_y, retain one with minimum B_x for each key (N_x,G_x). For any other predecessor of that key, the representative has the same k and same incoming cap. If the discarded predecessor fits its own labels B_x<=k, the representative fits too. The carry inequality still holds because the representative belongs to the prefix. All remaining pair/head gates are identical. Thus discarding the other predecessor cannot destroy an admissible transition. Conversely every transition from the representative is an actual admissible transition. Inducting over boundaries proves the sweep returns a terminal path if and only if one exists in the stated state model. The minimizing packing also loses no feasible path in this model: it only decreases the two label-size constraints (incoming fit and outgoing consumption), increases the available rank budget, and leaves carry and cap unchanged. When S=0 using G=1 only relaxes the gates. This is completeness for the stated caps and normalized carry window, NOT all possible tensor witnesses or all arbitrary allocations.

There are O(sigma*6) states at a boundary, <=3 possible N and <=6 cap keys in the prefix (18 buckets); a single ordered sweep costs O(sigma*6^2) per boundary, rather than trying every pair of states, O(sigma^2*6^2). Packing costs O(6^2*m). Since sigma<2L, the total number of arithmetic gate evaluations is O(a*m*6^2), excluding integer bit complexity. For the actual small caps the previous constant-size endpoint formula in ../uniform-carry-and-closed-schur/PROOF.md computes exactCost with at most two evaluations. The general recurrence replaces per-format mode, shift, capCode and slackCode witnesses by a deterministic search with a proved dominance rule. No rank matrix calculations are used. It does not assert that all unbounded (a,m) have a reachable terminal.

## Exact replay
Input ../refined-uniform-bands/remaining.csv, Git blob 72726eb6b696313c7ea241867bba60fda643c7ca. Only a,m are read; old mode/shift/cap/slack values are unused. First test c=eps only, then the full sweep if necessary. Run verify.js with Node.js and that CSV path. The executed JS function is the same source in verify.js; the Node SHA wrapper is supplied but was not executed in the connector runtime. The connector reported the pinned input blob. Every recovered path is audited by reconstructing actual group sizes, checking all transfer identities/label counts, and independently enumerating the four original rank parameters to compare the exact endpoint maximum (also for ambient-gate paths). All integers in this data set are safely representable JS integers. Results:
{
  "formats": 312,
  "fixed": 213,
  "variable": 99,
  "fail": [],
  "trials": 151144,
  "peak": 160,
  "tuples": 136449,
  "pairs": 2946,
  "heads": 150,
  "groups": 22381,
  "even": 162,
  "odd": 150
}

Thus all 312 remaining input formats admit deterministic schedules, including the last 115 which failed the previous sufficient global envelope. Together with the previously established regions covering 568 of the original 880 schedules, this removes the NEED for individual encoded witnesses on the arithmetic route. This is finite verified arithmetic existence, not a uniform analytic proof over all parameters. The 107 literal-anchor forms and unbounded geometric premises remain separate. A Lean implementation with sound packing reconstruction, prefix dominance, exact endpoint lemma, coverage of the finite dispatch range, the retained geometric pair/triple theorems and final exact-target assembly remains required. No Lean compile, kernel check, axiom audit or official checker run for this package. The old 2854-file / 35.1 MB proof is unchanged; actual new closure size and checker resources unmeasured.

Sources pinned at 796d38c8b2e83cff9aee8939fac446ddee8af730: ResearchVerification/Friedland/SquareH2/EvenCountSchedule.lean (f48316587588d83f29fde07de4e8340e0ca5c7d4), OddCountSchedule.lean (007ca0c9aaa644e71749a1456d5776878959bad7), StructuredMinrankCover.lean (5a593236af0be0d10679a1f9822681b2cbe9a94c); ../compact-carry-generation/PROOF.md and ../uniform-rank-envelope/PROOF.md. Context: Abo, Ottaviani and Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191, not used to infer the target directly.
