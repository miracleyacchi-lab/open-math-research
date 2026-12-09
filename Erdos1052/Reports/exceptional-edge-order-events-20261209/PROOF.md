# Exceptional-edge and source-order event bound, without a leaf count hypothesis

2026-12-09 JST. M/C/O: elementary mathematical proof of a restricted boundedness criterion and exact executed finite regressions; the assigned original H2 remains OPEN. User requested unconditional boundedness of a, not a further relative estimate. This report does not prove that missing theorem. Start ledger 0f5287f139c23dcc2fe236cf07a7f63f87bed15c (5385 lines retrieved). Compared prior all-length-fibonacci, unit-row-cut (which counts leaves among the exceptional vertices), zero-charge-quotient-rigidity section 8, shared-frontier-ray-gap, assigned-h2-proof-audit and relevant order/closure records. Literal original H2 is the same assigned a-bound with all e and a congruence filters. No additional assumption is inserted into that original target. Targeted comparison, not independent reproof of the entire archive or worldwide priority claim.

## 1. Definitions and theorem

Assume exact E:
(2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p,
where a,e are positive and P is a finite set of distinct ordinary primes other than 2,5. Every ordinary prime has exactly one supplier in the two source integers or the ordinary rows. Each ordinary child q of p satisfies q|p+1 and q<p. Hence the ordinary forest decomposes into the two complete source forests D2,D5. Set F(A)=prod_{p in A}(1+1/p). Then
F(P)=2/[(1+2^-a)(1+5^-e)] < T_e=2/(1+5^-e)<2.

Call an internal (nonleaf) row regular if it has exactly one ordinary child q and p+1=2q. All other internal rows are exceptional. Let
  J=sum_{exceptional internal p}(1+number of ordinary children of p).
In particular no leaves are counted in J, whether pure or mixed. Remove every downward edge issuing from an exceptional internal vertex. The remaining graph is a disjoint union of ascending unit paths. A simple path starts at an original leaf and ends at a true source root. A special path is any other path. There are at most J special paths: its bottom is an exceptional row or its top is an immediate child of an exceptional row. Each such bottom or child slot identifies at most one path.

For a simple path ending at true root r of beta^N+1 (beta=2 or5, N=a or e), let d=ord_r(beta)/2. Define one order event per distinct pair (beta,d) occupied by simple paths, with numeric event coordinate d. Define one special event per special path, with coordinate its bottom prime. Let L be the number of events (multiplicity between types or sources is allowed). Since ord_r(beta)=2d, d|N and N/d odd, the number of order events is at most tau(a_odd)+tau(e_odd). Thus L<=J+tau(a_odd)+tau(e_odd), where n_odd=n/2^v2(n).

Define, for integers B>=3 and a fixed upper bound J0>=J,
  U(B)=B*2^B,
  V(B)=5^B+1,
  m(B)=64(V(B)^2+J0+1),
  B_0=3, B_{i+1}=U(2^m(B_i)).
If L<=L0, then the following is an explicit genuine bound:
  **a < m(B_{L0}).**

In particular fixed bounds on J and tau(a_odd)+tau(e_odd) imply a uniform bound on a, with NO assumed bound on leaf count, total ordinary vertices, depth, size of primes, or cross transfer X. The stronger formulation uses only occupied simple-path orders, not the total divisor counts.

## 2. Unit paths and event grouping

Every retained ascending edge is q -> 2q-1. A path starting at prime s has labels 1+2^i(s-1). If it reached i=ord_s(2)<=s-1, the corresponding label would be a larger multiple of s, impossible. Thus its endpoint is less than U(s)=s*2^s. Its abundance is at most (s+1)/(s-1), either by exact telescoping or the usual Graham path bound.

For an event cutoff B keep entire paths corresponding to events <=B, and let I be their union. Every kept label is <=V(B): for a special path its start is <=B and endpoint <U(B)<=V(B); for a simple path its true root r divides beta^d+1 with d<=B, so r<=5^B+1 and all other labels are smaller. This grouping is why arbitrarily many regular leaf-started paths need not be individually counted as events.

Let M=2^m with m>=1. Suppose there is no event with coordinate in (B,U(M)]. Then every omitted special path starts above M. Every omitted simple path has d>U(M), so its root r>=2d+1>U(M); its start must be >M, by the unit-path endpoint bound. Hence ALL omitted paths start above M, independently of their number or depth.

## 3. Uniform tail and rational gap

Original leaf starts are distinct primes s=2^h5^w-1, h>=1,w>=0. For starts above M=2^m, sum of 2/(s+1) is bounded by the entire smooth-grid tail:
  sum_{h>=1,w>=0,2^h5^w>M} 2/(2^h5^w) <= (4m+5)/M.
Indeed for w=0,...,m the geometric sum over h is <=4/M for each w. For w>m the whole tail sums to (1/2)5^-m<=1/(2M). Exceptional starts are at most J0, so their sum of 2/(s+1) is <=2J0/M. The path products and finite inequality prod(1-x_i)>=1-sum x_i give
  0<=F(P)-F(I) <= F(P) sum_omitted 2/(s+1)
                  <=(8m+10+4J0)/2^m.
This requires no transfer bound and no leaf count bound.

Let D=prod_{p in I}p, with empty product1. Since all kept labels <=V=V(B), D<=V^V<=2^(V^2). We have F(I)<=F(P)<T_e<2. If 5^e>=4D, then 2-F(I)>=1/D and 2-T_e=2/(5^e+1)<1/(2D), so T_e-F(I)>1/(2D). If 5^e<4D then T_e has denominator <=5^e+1<=5D, and the strictly positive rational difference has denominator <=5D^2. In all cases
  T_e-F(I)>=1/(5D^2)>2^(-2V^2-3).
This uniform gap works for fixed or growing e. No assumption about the sign or rationality of an infinite product is used.

If a>=m=m(B), absence of an event in (B,U(2^m)] would imply
  T_e-F(I) <= 2^(1-a)+(8m+10+4J0)/2^m
             <= (8m+12+4J0)/2^m
             < 2^(-2V^2-3).
For the last inequality put S=V^2+J0+1, m=64S. Then 8m+12+4J0<=528S, m-2V^2-3>=59S, and 528S<2^(59S) for positive integer S. Contradiction.

Consequently every a>=m(B_i) forces at least one event in (B_i,B_{i+1}]. If a>=m(B_{L0}), the L0+1 disjoint successive intervals each require an event, contradicting L<=L0. This proves the theorem.

## 4. Fixed-e corollary and remaining missing bound

Write X=v5(2^a+1)+sum_{D2}v5(p+1), Y=sum_{D5}v2(p+1)=floor(X log2 5), X<=e. Then |D5|<=Y<3e. Its contribution to J is at most 2|D5|<6e (total child edges at most |D5|). Hence for e<=E0 and binary exceptional-edge statistic J2<=J20, one can set J0=J20+6E0.

Use the earlier paper theorem in Reports/zero-charge-quotient-rigidity-20261207/PROOF.md section 8, which gives Omega(u)<=2X+1 for the odd quotient u=a/2^v2(a), by charge additivity along prime-multiplier chains and exclusion of consecutive pure increments. Consequently tau(u)<=2^(2E0+1), and trivially tau(e_odd)<=E0. Thus choose
  L0=J0+2^(2E0+1)+E0.
The preceding explicit bound proves fixed-e finiteness under a binary J2 cap alone; there is no leaf upper bound prerequisite. This uses the cited earlier quotient theorem, not a newly independent complete reproof of it.

On any hypothetical fixed-e a-divergent sequence J2 must tend to infinity. A bounded number of exceptional internal rows of bounded degree cannot account for divergence, even with unboundedly many separate leaf-started unit paths. More generally J plus the occupied simple-order event count must diverge along any a-divergent sequence.

However no uniform bound on J2 is proved from E or literal H2; pure nonunit unary rows and high-degree pure branching rows need not consume five charge. Thus this does not prove unrestricted fixed-e finiteness or the absolute original H2 bound. The all-length Fibonacci inequality remains a relative estimate, not a solution. No claimed completion percentage.

## 5. Actual verification and provenance

Executed standard-library Python check.py twice in the working container; cmp succeeded. Output: constant_controls=504, event_gap_controls=294, exact_rational_gap_controls=1034, known_E_outside_H2=3, local_admissible_sources=9, partition_checks=15, path_checks=27, simple_order_checks=14, smooth_tail_controls=64, source_inputs=36, special_path_checks=13, PASS. Counters overlap; local admissible closures are not necessarily full E, and known E controls (a,e)=(2,1),(6,1),(18,4) are outside literal H2. The symbolic proof, not the finite checks, covers all sizes. Checker SHA256 ce9a19001587f0e32ced23e221cf57a602ab25e00150b78814c29812916f4b68, stdout 4d9300f64fd9dfaf62cf200d9971dfc022df59abf434bd761ae3ac7766da7b49; local Git blobs a155d05001bc541cd513319ae92cf21f4d03f178 and aa2956cb4fd88280e831e16d093659789be79c53. Local lean and lake commands absent. No new Lean kernel or official checker/submission, no old-fork or assignment change.

Public status checked this turn: https://www.erdosproblems.com/1052, https://lefttosolve.com/p/Erdos1052.erdos_1052 and Google DeepMind FormalConjectures 1052.lean remain research open. Existing fixed-component theorem of Subbarao-Warren (1966), DOI10.4153/CMB-1966-018-4, and Graham (1989) squarefree odd-part result do not close the assigned repeated-five problem. Prior unit-row-cut and smooth-leaf-tail mechanisms explicitly credited; the new argument groups regular leaf-started paths by actual source half-order and counts only exceptional internal edges and occupied orders. Targeted historical review, not a claim that all earlier archive proofs have been independently verified.
