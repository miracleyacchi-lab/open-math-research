# Exact joint abundance-target support, tighter smooth-leaf tail, and an explicit unbounded relaxation witness
2026-12-15 JST. Direct attempt at an ABSOLUTE X cap in assigned odd-a H2, not another conditional e(X) estimate. Makes full total/binary rounded abundance support exact rather than independently maximizing/minimizing, tightens the unrestricted large-leaf tail by an exact compositeness sieve, and checks whether the finite prefix can reach 2 at all. Result: stronger all-X necessary transfer bands (density <0.275), but the absolute exclusion fails: an explicit admissible finite prefix has a strictly positive interval of R values satisfying the relaxed abundance inequalities even as a,e,X grow indefinitely. This is a precise obstruction to this finite-prefix relaxation, not an actual UPN, solution of H2, or proof that X is unbounded for actual UPNs.

## 1. Setup and exact unrestricted tail
Use established assigned odd-a single-five branch: e=4 mod8, X>=33, Y=floor(log2(5^X)), R=5^X/2^Y. Ordinary prime forests with distinct labels, row p+1=2^h 5^w prod(child primes), h>=1,w>=0, and all except isolated root 3 are 1 mod3. Fixed true roots 3 and 313 (descending chain 313->157->79); mandatory labels and edges supplied by complete trees rooted at 103,73,487,127,397,997,1279. Prior exact finite-prefix proof gives these implications without cutoff on X. Ordinary source abundances F_B,F_F obey
 R=(1+2^-a) F_B, 2/R=(1+5^-e) F_F,
 a>=Y,e>=X. Thus E=(1+2^-a)(1+5^-e)<Emax=1+4/5^33 and both ordinary products together give F E=2.
For even cutoff B, vertices <=B form complete trees (active roots need not be source roots). The tail path-cover argument already proved:
 F_full <= F_prefix V^r/(1-S), V=(B+2)/B,
where r is number of nonfixed active roots, and S bounds the sum of increments 2/(p-1) for ALL new true smooth leaves p>B. This follows because partitioning missing rows into ascending paths assigns each start attached to prefix to a distinct active root (at most r), with abundance <=V. Other paths start at true leaves 2^h5^w-1>B, distinct; each has abundance <=(p+1)/(p-1). Product of 1+x_i <=1/(1-sum x_i) when sum<1. No bound on missing count, primes, branches, X.
New tighter S: choose B=10^7, M=B^2. Enumerate ALL h>=1,w>=0 with B+1<2^h5^w<=M+1; require h+w odd since new p=1 mod3; discard any p divisible by a prime <=1000 (safe because p>B>1000). For survivors include 2/(2^h5^w-2) EXACT rationally; no need to certify survivor primality. For p>M append the old overcount
 S_M=2/(M-1) [2(floor(log5(M+1))+1)+5/4].
Hence S=sum over sieve survivors + S_M, valid for arbitrarily large leaves. Exact enumeration (independently rechecked by trial division of small primes): 178 parity-eligible pairs in intermediate interval, 54 survive sieve, ceil(10^12 S)=748649. The former all-pairs S_B was much larger. Emax unchanged.

## 2. Exact joint integer-grid support
For B=10^7 enumerate all prime closures by exact factorization p+1, removing multiplicity/descendant overlaps, fixed components, and enforcing all known mandatory edges within prefix. Two independent generators (SPF, separate sieve+trial factorization), reversed order on replay. Distinct closures disjoint iff their intrinsic true-leaf masks disjoint. Mandatory leaf bits must be consumed; optional leaves may be skipped. 5832 raw eligible closures, 399 free choices, 29 free candidate leaves. Let L=29.
Set N=10^6. For any component with rational abundance f, use log series with positive rational remainder upper bound (common.py, identical to prior verified log_bounds): t=(f-1)/(f+1); ln f between 2 sum_(j=0..23) t^(2j+1)/(2j+1) and that plus 2 t^49/(49(1-t^2)). Obtain integers l=floor(N lower), u=ceil(N upper) and check u-l<=1 for ALL components. Each choice has a leaf mask m and rounded lower log l; duplicates (m,l) can be merged IN THIS ROUNDED MODEL ONLY, as identical data. All color choices for a connected prefix tree carry same full component.
Let F_fixed=F_3 F_313=(4/3)(320/313), T=2/F_fixed. Full free lower-log sum s satisfies
 s/N <= ln(F_prefix/F_fixed) <= (s+L)/N.
Every actual candidate satisfies F_prefix<=2, and Emax F_prefix V^L/(1-S)>=2. Thus s lies in
 [l(T(1-S)/(Emax V^L))-L, u(T)]
with outward rounding (integer endpoints). These necessary inequalities account for unbounded missing forest. Computed target interval 383311..383348.

For each unused leaf mask M, define reachable total log bitset Tot(M). Choose first leaf bit x. If optional allow Tot(M-x) unshifted. For each allowed component mask m containing x, m subset M, include Tot(M-m)<<l. For mask 0 only sum0. Truncate at upper target s (all l nonnegative). This is exact reachable support of rounded TOTAL logs, not just extrema.
Then define J(M,s) as bitset of reachable BINARY log sums from covers of M with TOTAL log sum EXACTLY s. Base J(0,0)=1, J(0,s!=0)=0. For optional x allow J(M-x,s). For every m,l as before with (s-l) reachable in Tot(M-m), include
 J(M-m,s-l) | (J(M-m,s-l)<<l).
These two possibilities are five or binary color of SAME selected component. This recurrence is exact in rounded model by induction on leaf mask; does not separately maximize a total potential and minimize total actual while holding binary sum. Memoization maxsize does not change any result. Union J(full,s) over reachable s in target interval.
Actual ln R=(ln F_B)+(ln(1+2^-a)). If binary rounded lower sum k survives, its lower log is (l(F_3)+k)/N. The upper reaches (l(F_3)+k+J0)/N where
 J0=L+u(Emax V^L/(1-S)) + (u(F_3)-l(F_3)).
This combines tail logarithm in one exact upper rounding (not individually per-tree rounding). Here J0=37. Merge intervals. These are necessary only; rounding and missing-forest bound can admit spurious candidates.

## 3. All-size restriction and exact replay
38 total lower grid sums survive; 189944 binary lower sums survive. Both generators and opposite leaf order agree on the 12 merged N*ln R bands:
 [287682,294930], [295210,310972], [337742,345170],
 [345270,361171], [379249,403567], [429309,453766],
 [504983,529440], [555145,579500], [597578,613479],
 [613542,621007], [647740,663539], [663782,671067].
Width=190376 grid units; hence upper natural density of actual possible X <=190376/693147<0.275, from irrationality of log_2 5 and equidistribution of irrational rotation, with ln2>=693147/10^6. Prior joint relaxed density cap 191066/693147<0.276. Finite exact tests through X=10000 retain 2738, exclude 7230 of range X=33..10000. X=33 still survives. Density <0.275 does NOT imply finiteness, and cannot be offered as the requested absolute cap.

## 4. Direct obstruction: even exact rational interval is nonempty for limit E=1
Run target at grid N=10^7, tighter tail; choose target total and reconstruct a finite forest. Independently factor all primes/children in witness.py using exact trial division. The following 21 nonfixed maximal prefix roots (NOT claimed actual source roots) together with 3,313 give a valid 68-vertex prefix with pairwise disjoint closures, all required labels and edges:
 4999,199999,204793,255847,639949,819157,1236979,
 1999957,2401513,2499997,2620927,2620951,3124999,
 3272239,3276799,3985999,4194271,5242807,7812499,9917059,9999511.
With exact rational F_prefix and r=21,
 1.999998305779 <= F_prefix <= 1.999998305780 <2,
 2<2.000008203093 <= F_prefix V^21/(1-S) <=2.000008203094.
All displayed bounds rounded outwards using integer arithmetic. Thus even discarding rounding errors and imposing LIMIT E=1 (so not relying on finite a,e or X) the target 2 lies strictly in allowed abundance interval.
Stronger: color every nonfixed component binary and fixed roots naturally. Let A=F_B,prefix, C=F_F,prefix=320/313. Since AC<2<AC V^21/(1-S), and S>0, the interval
 I=(max(A,2(1-S)/C), min(2/C,A V^21/(1-S)))
is nonempty. Exact witness.py verifies the following strictly interior rational subinterval:
 [1956248535457/10^12, 1956249999999/10^12].
For every R in this subinterval, the necessary inequalities A<R<A V^21/(1-S) and C<2/R<C/(1-S) are strict. The combined global tail constraint also allows 2/(AC) by above strict inequality. For arbitrary large X with R=5^X/2^floor(X log2 5) in this interval, and any a>=Y,e>=X fulfilling the exponent parities, the corrections (1+2^-a),(1+5^-e) approach 1 uniformly, so all these relaxed abundance inequalities continue to hold eventually (strict compact interior). R values visit the interval infinitely often by irrational rotation. This establishes that this particular finite-prefix + uniform tail relaxation ADMITS arbitrarily large integer transfers, even using exact rational prefix (not roundoff). It does NOT construct an actual completion by distinct primes or satisfy true root-source identities. It does NOT show actual UPN X unbounded or that stronger structural/norm/ordering inequalities cannot bound X. It isolates the failure of this direct abundance-only cap even after tightening.

## 5. Reproduction and source
Run from this report directory (common.py contains prior exact closure and rational log routines):
 python3 target.py 10000000 1000000 --tight-tail --independent --skip-witness
 python3 target.py 10000000 1000000 --tight-tail --reverse --skip-witness
 python3 target.py 10000000 10000000 --tight-tail --independent --witness-only
 python3 witness.py
 python3 rotation.py
Use saved logs tight10m.log, tight10m_replay.log, tightwitness.log, witness.log, rotation.log. Replays agree on all final bands and exact density. Independent witness trial division verifies the rational interval.
Sources: assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; prior mandatory labels and bands global_prefix_cover/PROOF.md (existing repository report global-prefix-cover-20261215; local source inspected); earlier fixed components https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215 ; preceding simultaneous norm constraints https://github.com/miracleyacchi-lab/open-math-research/tree/3028222dd2d90c56ea03891558513411d7d0fde8/Erdos1052/Reports/simultaneous-root-norm-20261215 .
No unconditional absolute bound on X,a,e, no Lean verification or official H2 closure. The failed target-gap test is explicitly recorded to avoid treating conditional e(X) or density as absolute boundedness. Remaining requirement: actual distinct-prime continuation with exact source products must be restricted beyond this relaxation.
