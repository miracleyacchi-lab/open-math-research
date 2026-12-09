# Paired prefix-defect bounds for unitary-perfect source exponents (2026-12-09 JST)

Status M/C/O: elementary mathematical partial result, actual exact arithmetic regressions, original H2 OPEN. Starting full ledger blob ede4d7f765ef9d03fd723f68d7cc112df2dce3dd (5362 lines), targeted comparison of charged_prefix_20261202 (ledger line 1095), terminal-frontier-20261203 (exact one-row five-prefix defect recurrence), all-packet ancestral cuts, prior fixed-count and bounded-defect arguments, smooth-exception-elimination-20261209 and signed-all-parity. The new step is a positive divisibility inequality coupling two consecutive large own-base exponents; the one-row prefix recurrence and tail method are inherited. Not independent archive-wide reproof or worldwide priority claim. No extra H2 congruence restrictions are used.

## 1. Setting and general statement

Exact E: (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod P, a,e positive, P distinct ordinary primes outside {2,5}. Ordinary valuation one gives the disjoint complete source forests D2,D5. Write X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). Exact cancellation gives
    (1+2^-a) F(D2)=5^X/2^Y,
    (1+5^-e) F(D5)=2^(Y+1)/5^X,
    X>=1, Y=floor(log2(5^X)), X<=e.
Here F(S)=prod_{p in S}(1+1/p), and F(P)<2.

The new all-size five-source bound, with C=ceil(log5(10(Y+1)^2)), is
    **e+2C <= 2^(Y mod 2) 3^floor(Y/2) (X+2C).**
In particular e=O(X*5^[(log2(3)/2)X]), log2(3)/2=0.792481250360578... . The prior charged-prefix upper bound is e<=5^X(X+floor(log5(3X))) (and its stronger variant with the actual number of positive-five-charge rows). The new global asymptotic exponent is smaller. For numerical use take the minimum of valid upper bounds; not a claim of uniform improvement for every small parameter or every sparse-five-charge forest.

Binary companion, r=|D2| and C2=ceil(log2(20(r+1)^2)):
    **a+2C2 <= 2^(r mod 2) 3^floor(r/2) (Y+2C2).**
This improves the exponential-in-vertex-count scale of a simple one-row doubling proof; does not bound r from e. At fixed e, Y is bounded, so a-divergence requires r >= 2 log_3(a) - O(log log(a+2)), and no finiteness follows.

## 2. Exact prefix identity and one-row bound

Unify both sources with beta=2 or5, gamma=7-beta, N=a or e, forest S=D2 or D5. Let Z=Y or X respectively, B=X or Y+1. Then T=gamma^B/beta^Z=(1+beta^-N)F(S), Z>=0, F(S)<2. List the r ordinary primes in increasing order p1<...<pr. This order is important for the tail estimate. At prefix of i rows let H_i=sum v_beta(p+1), W_i=sum v_gamma(p+1), R_i product of its frontier roots (roots in this prefix, not necessarily true source roots). Put
    z_i=Z+H_i, Q_i=gamma^(B-W_i)R_i, delta_i=Q_i-beta^z_i.
The prefix cancellation identity gives Q_i/beta^z_i=T/F(prefix)=(1+beta^-N)F(remaining)>1, so delta_i is a positive integer. Initially z_0=Z; finally z_r=N and Q_r=beta^N+1, delta_r=1.

For the next row p=p_(i+1) write p+1=beta^h M with h=v_beta(p+1), M=gamma^w J, J product of ordinary children. Unique supply ensures each child is a current frontier root, so J divides R_i. The remaining cross budget includes w, hence M divides Q_i. Updating the prefix gives
    Q_(i+1)=Q_i p/M, z_(i+1)=z_i+h,
    delta_(i+1)=beta^h delta_i-Q_i/M.
Consequently the NEW paired starting point is the strictly positive integer
    **delta_i+M delta_(i+1)=M beta^h delta_i-beta^z_i**, divisible by beta^min(z_i,h).
The left side is positive, which prevents cancellation in this congruence. All these are exact identities for arbitrary branching.

Since every remaining prime is >=p, the complement-product inequality gives
    F(remaining)-1 = F(remaining)*(1-prod_{q remaining}(1-1/(q+1)))
                    <=2r/(p+1).
Thus
    delta_i <= 2r beta^(z_i-h)/M + 2 beta^(z_i-N).
If h>=2, then z_i+h<=N and the correction term is <=1/2, hence <=delta_i/2. Therefore
    M delta_i <=4r beta^(z_i-h).
On the five side the same bound holds for every h>=1, since 2*5^-h<=2/5<1/2, and M>=2 implies delta_i<=2r*5^(z_i-h). On the binary side M>=1, so use delta_i<=4r*2^(z_i-h). For either source take C_beta to be the least integer with beta^C_beta >= c_beta(r+1)^2, where c_5=10,c_2=20. It follows that
    **h<=z_i+C_beta**
for all rows with h>=2, and trivially for smaller h (C_beta>=1). On the five side this also holds for h=1 directly.

## 3. Two-row growth is at most triple

Write z=z_i, h=v_beta(p_(i+1)+1), k=v_beta(p_(i+2)+1), C=C_beta. If either h or k is <=1, the one-row inequality immediately gives z+h+k<=3z+3C (indeed <=2z+C+2, using z>=0,C>=1). Otherwise h,k>=2, and apply the tail bound at both prefixes. The positive divisibility identity implies
    beta^min(z,h) <= delta_i+M delta_(i+1).
For beta5,
    delta_i+M delta_(i+1)
        <= 2r*5^(z-h)+8r^2*5^(2z-k)
        <=10(r+1)^2 * 5^max(z-h,2z-k).
For beta2 the corresponding coefficients are 4r and 16r^2, bounded by 20(r+1)^2. Thus in both cases
    min(z,h)<=max(z-h,2z-k)+C.
Since h<=z+C, also h-C<=min(z,h). It follows that either
    2h<=z+2C, or h+k<=2z+2C.
In the first case k<=z+h+C implies z+h+k<=2z+2h+C<=3z+3C. In the second, z+h+k<=3z+2C. We have proved the uniform two-row inequality
    **z_(i+2)<=3 z_i+3 C.**

Shift each z by 2C. A single row multiplies the shifted upper bound by at most2, and a pair of rows multiplies it by at most3:
    z_(i+1)+2C<=2(z_i+2C),
    z_(i+2)+2C<=3(z_i+2C).
Pair consecutive rows from the beginning, leaving a last single row if r is odd. Hence
    N+2C<=2^(r mod2)3^floor(r/2)(Z+2C).
This also covers r=0. Five side r<=Y, since each p+1 has positive 2-adic valuation; increasing r to Y and C to ceil(log5(10(Y+1)^2)) preserves the derived bound by applying the same argument with that larger C. The factor 2^(r mod2)3^floor(r/2) is increasing in r. This proves Section1.

A five-source refinement retaining actual zero rows: if m is the number of positive-own-charge rows, split their consecutive runs in the sorted order and let P=sum floor(run_length/2). Zero rows do not change z. Pair the positive rows within each run and leave singletons. The same reasoning gives
    e+2C<=3^P 2^(m-2P)(X+2C),
where C may use actual r. This is useful when most charge-bearing rows are consecutive; it does not replace the prior sparse-row estimate if its constants are better.

## 4. Broader unitary-perfect setting

The proof works for a prime-power source beta^N+1 in any unitary perfect number, with all prime-power bases of exponent >=2 (and 2) treated as special bases, and all remaining odd squarefree primes as ordinary. Ordinary valuations again give disjoint complete descendant forests rooted in the ordinary factors of special sources. Fix a special source, and assume Z=N-sum_S v_beta(p+1)>=0 (automatic for odd beta, and for beta2 when at least one repeated odd prime exists because its source already supplies a factor2). For each other special base gamma, let B_gamma=v_gamma(beta^N+1)+sum_S v_gamma(p+1), and W_(gamma,i) its used prefix charge. Cancellation now gives the same identity with Q_i=R_i prod_(gamma!=beta) gamma^(B_gamma-W_(gamma,i)). Q_i/M_i is integral, where M_i=(p_(i+1)+1)/beta^h, and the exact normalized source/forest factor is <=2 by full unitary perfect abundance. Use C=ceil(log_beta(20(r+1)^2)), treat h<=1 trivially, and repeat the argument without any need to bound the number of other repeated bases. Hence the same general bound N+2C<=2^(r mod2)3^floor(r/2)(Z+2C) holds under Z>=0. This is only an exponent bound relative to actual source forest count and missing own charge; no proof of finiteness of all UPN. If beta2 is the sole special base the Z>=0 hypothesis may fail (Graham's separate squarefree-odd-part theorem already treats that case).

## 5. Evidence and limits

Executed Python standard-library exact Fraction/integer check.py in the working container, twice with byte-identical stdout (cmp exit 0). The log records 789018 abstract exponent optimization cases, 53658 synthetic positive divisibility identities, 59235 synthetic feasible-pair controls, 38 actual admitted local rows, 26 actual adjacent row pairs, 52 local source inputs, 9 valid closures, 14 admitted source checks (including repeats from 3 genuine E balances outside H2 at (a,e)=(2,1),(6,1),(18,4)). Counters overlap and are not an enumeration of H2 solutions. Sum of all reported counters 902053. check.py SHA256 c3af8d3f3a5313c693415d376279e8048ee839e3bd94f8d102fb1507755a2d04, Git blob bd6e39af1e09682b4ea2bc1ed90e585b6478a3a7; stdout SHA256 4fb80f3e0ea96f88cd272e1ed410adb69ac69851b38df48abaec899f9eb8bf80, Git blob f9620d0678e5a3d5ea8fd29e0f7377566da238b8. Tests support the elementary proof, not replace it. The general multiple-special-base extension is symbolic; checker covers the two-special-base instance. Local command -v lean and lake returned no executable; no Lean/kernel or official checker or submission. Public problem https://www.erdosproblems.com/1052 checked OPEN during this turn. Prior Subbarao-Warren fixed-prime-count and Graham squarefree-odd-part finiteness do not establish this H2. No claim that every past proof has been independently reproduced.

Original H2 remains OPEN: bounded X still leaves binary a unbounded in the absence of a uniform r or ancestor-order bound; unbounded X is also unresolved. The new relative e upper bound is not a uniform absolute e upper bound. No old-fork writes, assignment changes, official submission, or completion percentage increase.
