# Large-hub pruning and the first charged subtree (2026-12-15)
Paper-level M/C/O; no Lean/kernel/checker or official node closure. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, both R2 children, both parities and 8|e sibling. General 1052 results below. Start main 0f2f7ac7d648c33323414077eaeeae345749a62d.

## Dependencies
Prior pure-forest-gap-20261209/PROOF.md part A (G): every finite pure ordinary forest with abundance F_A<2 has F_A<2-delta, delta=2^-35. This is a finite prefix certificate with analytic tails; reviewed but not rerun. Prior sieve-reciprocal-mass-tightness-20261215/PROOF.md, commit 84c8e9ef5d2a0c0f68d90422ec168532f11f489d (P): for every even m>=2, sum_(q>M, q and mq-1 prime) 1/q <=4000(m/phi(m))^2/ln M (Selberg upper sieve, G. Oh, Applications of the Selberg Sieve, Thm 1.1). Reviewed, not newly proved.

## Pruning
For actual unitary perfect n let a=v2(n), P ordinary odd primes with exponent one, R repeated odd bases, S=sum_R 1/q, U=sum_R 1/q^2, F=2/(1+2^-a). Ordinary child edges p -> q|p+1 decrease; each ordinary q has unique supplying factor with multiplicity one by prod(p^f+1)=2n. Choose one child per internal vertex; an ascending path has next-1>=2(p-1), reciprocal sum <=2/(p-1)<=4/(p+1), part above even B <=2/B.

For integer M>=2 retain A_M, ordinary vertices whose complete descendant subtree contains no row charged by any q in R with q>M. Also retain repeated powers with base <=M. Denote their abundance product F*_M (not a UPN). Then
    0<=F-F*_M<=6/M+128000 exp(S+8U)/ln M.                 (1)
The removed ordinary vertices are ancestor-closed. Select one removed child whenever possible to partition them into ascending paths. A start p has no removed child and supplies q>M in its own row. If it has an ordinary child r, all children are retained; select one r. Distinct starts have distinct selected r by unique supply, p+1>=2qr, p-1>=qr. Their path reciprocal sum totals <=(2/M)sum_retained 1/r<2/M, since retained abundance is <2. The other starts are leaves p with p+1=mq, m even supported on {2} union R, q>M. Enlarge to all such m,q prime q,mq-1, allowing overcount. By (P),
    sum_start 1/(p+1) <= (4000/ln M) sum_m (m/phi(m))^2/m
     = (16000/ln M) prod_R(1+q^2/(q-1)^3)
     <=16000 exp(S+8U)/ln M.
The even factor is sum_(h>=1)4/2^h=4. The Euler inequality follows from q^2/(q-1)^3<=1/q+8/q^2; the difference after clearing denominators is 8(q-1)^3-q(3q^2-3q+1)=5(q-3)^3+24(q-3)^2+32(q-3)+7>=0. Leaf-started paths have reciprocal sum <=4 times the displayed leaf sum. Removed repeated powers contribute <=sum_(k>M)1/k^2<=1/M. F-F*_M<=F sum_removed 1/x<=2 sum_removed 1/x, proving (1). No count, exponent, depth or leaf cap.

## Moving bases
If R nonempty put Q=min R, r=|R|, M=Q-1. F*_M is pure, and U<=1/M. By (G),(1),
    exp(S)>[delta-2/(2^a+1)-6/M](ln M)exp(-8/M)/128000
when bracket positive. For a>=38,M>=2^40 bracket>delta/2. Thus S>ln ln M-ln(256000/delta)-8/M. Bounded S forces bounded Q even for unbounded r; on a->infinity sequence of bounded S at least one fixed repeated base occurs along a subsequence.

On any Q->infinity sequence a->infinity: dyadic balance bounds odd component count by a+1. Bounded component count implies finiteness, sorting prime powers and thinning each coordinate to fixed or divergent; fixed core abundance must equal 2 in limit, contradicting positive extra factors. Now exp(S)>=(delta/128000-o(1))ln Q, so r>=Q eventually by S<=r/Q. Set T=r ln r. Mertens' second theorem gives S<=sum_(Q<=p<=T)1/p+r/T<=ln ln r-ln ln Q+o(1). Combine to obtain liminf ln(r)/(ln Q)^2 >= delta/128000 and liminf ln(a+1)/(ln Q)^2 >= delta/128000 since r<=a+1. This rules out bounded-S all-moving-hub escape, but does not bound S or a globally.

## First charged ordinary subtree, R={5}
For e>=41,a>=38 there is an ordinary p<=2^48 with 5|p+1: prior frontier-gap-stable-components-20261215 bound F-F_B<=(2k^2+18k+50)/2^k at k=48 plus 2-F<2^(1-a) is <delta. Without a charged ordinary row <=B, F_B is pure, since 5^e>B and descendants decrease. Contradicts (G).

Refinement: for a>=40 choose p<=2^43, for a>=37 choose p<=2^44. Leaf x=p_leaf+1=2^h5^w, h>=1,w>=0; w=0 implies h prime; w>0 requires gcd(h,w)=1 and h+w odd (otherwise composite). Enumerate through C=2^56, rejecting x-1 if divisible by a prime <=100000 with square <=x-1; survivors not claimed prime. N_k counts candidates x<=B=2^k, T_k sums reciprocals of candidates B<x<=C plus all parity-eligible labels x>C. For w with 2*5^w<=C, first allowed h above cutoff contributes 4/(3x) by geometric sum; first two w beyond cutoff contribute 25/(18*2^(1+w mod2)*5^w) each. Independent checks N43=54,N44=56,8BT_k<23. Path bounds imply F-F_B<=4N_k/B+8T_k+2/5^e. For (k,a0)=(43,40),(44,37), adding 2^(1-a0) gives <delta, exact checks. Choose smallest charged p. All descendants below p have zero five charge. Cancellation gives p F_subtree=2^H5^W<2p<=2B, H=sum v2(v+1), W=sum v5(v+1)=v5(p+1)>=1. Thus H<=41,W<=18 if a>=40; H<=42,W<=18 if a>=37. Actual owner may be either source; this bounds first charged height in at least one forest, not necessarily binary delta_X. No cap on a,X,L,K or binary height alone.

## Verification and scope
Local check.py and independent.js passed twice with identical logs within each implementation; Python also 495 pruning controls on the five known UPN. Finite checks are not a finite search for unknown UPN. Prior pure-gap finite certificate not rerun; sieve dependency paper-level. Targeted novelty audit only. Official H2/R1/R2 children open on retrieval; R3.H1 sibling open; upper R1.H1 Lean-checked 2026-11-27, original open. PR169273 merged 2026-12-05 reduction only. Authenticated lease/full tree not verified. No new Lean, checker, submission or closure. Sources https://www.erdosproblems.com/1052 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; https://github.com/lefttosolve2/open-math-agents/pull/169273 ; https://web.math.princeton.edu/~gyujino/Selbergsieve.pdf ; https://link.springer.com/article/10.1007/s11139-024-00893-8 ; Graham 1989 and prior reports above.
