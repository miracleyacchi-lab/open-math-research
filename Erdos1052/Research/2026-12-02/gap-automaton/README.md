# Erdős 1052 — even-run language and exact interval certificates for the charged half

2026-12-02 JST. Original H2 remains open; assignment unchanged. M = paper mathematics, C = executed exact checks, P = uncompiled, O = open. Starting shared ledger blob c1afebdcb53889ae366875408f7f3088174d3a85, including the previous charged-half result. This note builds on that theorem, not on a new Lean acceptance. The integrated exact balance, disjoint forests, and no_unary_uncharged_half are inherited from commit 2e097d213e8b7e4447bcde38f84bdfc2da48dc40. No increment of prior audited declaration counts. Existing charged-half W<=12 cases are regression controls, not new exclusions.

## 1. Notation and scope

Under the original exact H2 balance, assume e odd. Write a=2s with s odd, 5 not dividing s, s>=7, m=(s-1)/2. The two coprime Aurifeuillean halves of 2^a+1 are A_s^eps=2^s+eps*2^(m+1)+1. The charged half has source v5=1 and budget W=1+sum of v5(p+1) over its complete ordinary-prime forest; the other half has budget W_u=sum of v5(p+1). X=W+W_u. As proved in the previous charged-half note, W_u>=1 and the uncharged forest has at least two leaves. If the charged forest has one leaf, it is a single downward prime chain; the previous theorem gives, for any integer W0>=W,

    s <= 2[K+20+sum_(T=2)^W0 (g_T-1)]-1,
    K = bit_length(2*5^W0).

Here D=5^T, T>=2, chi(x)=+1 for x=1,4 mod5 and -1 for x=2,3 mod5. Bad residues x in [1,D-1] coprime to 5 are those with x even and x != chi(x) mod3. g_T is the largest cyclic distance between consecutive bad residues under x -> 2x mod D. Doubling is a single cycle on the units (order 4*5^(T-1)); x=6 is bad. These definitions and the descent cap are inherited, not assumed true for an arbitrary multi-leaf forest or even e.

## 2. Universal even-run bound (M)

Put x_{i+1}=2x_i-D b_i, b_i=floor(2x_i/D) in {0,1}. Then x_{i+1} mod2=b_i, chi(x_{i+1})=-chi(x_i). Define z_i=x_i chi(x_i) mod3. Since 2=-1 mod3, exact computation gives

    z_{i+1}=z_i+D b_i chi(x_i) (mod3).

A nonbad even residue has z_i=1. Consider any string of k+1 consecutive nonbad residues, and its k carries b_0,...,b_{k-1}. Between consecutive zero carries, the intermediate run of ones must have even length. Indeed the states immediately after the two zeros are nonbad even residues and both have z=1. The update over the intervening one carries adds alternating D chi(x_i), a unit mod3. The sum is zero iff their number is even. Initial and terminal runs of ones need not be even.

For k>=0 the number of binary words of length k in which every run of ones strictly between zeros is even is F_(k+3)-1 (F_0=0,F_1=1). Proof: the all-ones word contributes 1. If the first zero follows j leading ones, the suffix of length n=k-j-1 consists of tiles 0 or 11, optionally followed by a single 1. The number of such suffixes is F_(n+2): initial values 1,2 and recurrence by first tile (n>=2). Summing over j gives F_(k+3)-1. This counts an over-approximation, not exactly the words attainable for a fixed denominator.

Set k=bit_length(D); then 2^k>D. The carry word of length k encodes floor(2^k*x_0/D), which is injective on integer x_0 in [1,D-1]. Each run of g_T-1 consecutive nonbad residues is shorter than the unit cycle, so its max(g_T-1-k,0) starts of length-k+1 nonbad windows are distinct. They yield distinct allowable words. Therefore

    g_T <= k + F_(k+3).                                   (L)

More generally for any positive k, each word has at most ceil(D/2^k) initial integer residues, yielding g_T <= k+1+ceil(D/2^k)*(F_(k+3)-1). Formula (L) needs no numerical search. Let phi=(1+sqrt(5))/2 and alpha=log_2(phi)=0.6942419136... . Since F_n<=phi^(n-1) for n>=1 and k<=log_2 D+1, g_T<=k+phi^3 D^alpha. Consequently the inherited cap improves from O(5^W) to

    s = O(5^(alpha W)) = O((3.0567102507...)^W).

This is a uniform upper bound on s for charged one-leaf forests, no assumption of fixed W is used to state the inequality. It implies W >= (log s)/(alpha log 5)-O(1) for that class. It does not imply a uniform bound on W or s, and does not prove g_T=O(T). Combining with W_u>=1 gives a=O(5^(alpha X)) if L2=3. All statements require the inherited odd-e scope.

## 3. Exact interval splitting (C)

We replace exponential full-cycle enumeration by two exact recursive partitions of initial integer residues. Generator gap.cpp: at depth i a cell [lo,hi] has fixed c=floor(2^i*x/D), current residue 2^i*x-cD, and a mask of allowed initial x mod30. All initial units are represented once. At i=0 discard the bad residues via the mask. At i>0 parity of the current residue is c mod2. If it is even, require 2^i*x-cD = (-1)^i chi(x) mod3, which depends only on x mod30. Odd current residues are nonbad. Split at ceil(D*(2c+1)/2^(i+1)); the child prefixes are 2c and 2c+1. Empty cells/masks are pruned. In cells of at most 32 integers, compute subsequent actual residues until the first bad and record the maximum age and a witness. This exactly covers all starts, no floating point and no random sampling. 128-bit intermediate arithmetic is used; for the executed T<=16, all shifts and products fit. A full cycle contains bad x=6, so every direct continuation terminates.

Independent verify_gap.cpp: split initial integers into arithmetic progressions modulo30. Maintain progressions of CURRENT residues (first,step,count) and age, not original intervals/prefixes/masks. Since step is divisible by30, the bad predicate is constant throughout the progression. Bad progressions terminate. Nonbad progressions split at ceil(D/2), map each half by 2x or 2x-D. At <=24 entries directly advance every remaining value. Assert that no run reaches the claimed gap g, then independently validate a witness with g-1 good states. These two partitions are exact and give equal maxima. For T=2..8 language_audit.py also enumerates the whole unit cycle and verifies the language/count transition independently; all binary words of lengths 0..18 are inspected.

T=13..16 new exact rows (T,D,g,witness):

    13 1220703125 90 230017759
    14 6103515625 96 380678659
    15 30517578125 102 23808212791
    16 152587890625 110 123945023327

T=2..12 reproduce the previous maxima. Total cycle sizes implicitly covered 152587890620, NOT that many individually visited. Generator visited 66363147 interval nodes and directly continued 88555125 starts; verifier visited 43436064 progression nodes and directly continued 242116298 starts. language_audit.py checked 524287 words, 390620 actual transitions, 43411 pairs of consecutive zero carries with good endpoints, and 15 universal bound/witness controls. Full scans of T>8 were not used this run.

## 4. Strengthened three-leaf result (M/C)

For W0=16, K=39 and sum_(T=2)^16(g_T-1)=883, hence s<=1883. audit.py generates an explicit exact proper divisor, mod-3 failure, budget excess, or trial-division prime-chain certificate for every odd 7<=s<=1883 with 5 not dividing s. Independent verify.py checks the exact forced peeling and the witnesses. The 752 candidates comprise 421 mod-3 failures, 330 composite failures, and one local prime chain s=11, [397,199] (W=3). 938 chain labels checked, no unresolved finite cases. Prior local survivor a=22 is excluded by the inherited opposite-source rational inequality, which is independently rechecked from exact factorization and fractions in this run. The previous 428 candidates are a subset, not 752 new exclusions. 324 additional finite candidates are classified. Thus, under original H2 with odd e,

    charged one leaf => W>=17,
    L2=3 => X>=18,
    X<=17 => L2>=4.

This conclusion is for all exponents in the stated bounded-budget class, not just s<=1883, because the inherited descent cap uses the verified exact g rows. It neither establishes L2 bounded nor controls arbitrary X, multiple charged leaves, or even e.

## 5. Reproduction and limitations

Run bash RUN.sh with Python 3 and GCC/Clang C++17 (uses __uint128_t, supported by UCRT64 GCC); this builds two programs, reproduces the two interval tables, verifies all finite certificates, and checks the language bound. This directory contains the actual source and outputs. The initial verify.py adaptation retained the old five-column tuple unpacking; the new six-column parser was corrected before verification. Generator and independent verifier both completed; repeated Python JSON outputs compared equal. Lean/lake were not found in this runtime. A Lean candidate for the mod-3 transition is provided but NOT compiled; no new kernel or axiom audit. Universal language and descent bridge are paper mathematics, not a claimed Lean proof. Historical priority beyond the consulted project records is not asserted. Original H2 and both R2 children remain open. No official submission, beat/note, lease, or assignment change.
