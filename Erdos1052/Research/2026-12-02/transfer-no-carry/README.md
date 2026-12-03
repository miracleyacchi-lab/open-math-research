# Erdős 1052 — no-carry splitting of the transfer budget; a pure charged-half gap

2026-12-02 JST. M = paper proof; C = exact finite arithmetic verification; P = uncompiled Lean candidate; O = open. Original H2 and assigned ID unchanged. No claim of historical priority beyond the consulted research records.

## 0. Scope and prior evidence

Assume positive integers a,e, a finite set P of distinct ordinary primes (different from 2,5), and exact unitary-perfect balance

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.   (E)

Use complete disjoint source forests D2,D5, unique ordinary supply and the checked source cap v5(2^a+1)<=2. Put X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h, h=v2(p+1)>=1, t=v5(p+1). Exact cancellation gives

    T2 = 5^X / 2^Y = (1+2^-a) F(D2),
    T5 = 2^(Y+1) / 5^X = (1+5^-e) F(D5),
    F(S)=prod_(p in S)(1+1/p).

Both T2,T5>1 and T2*T5=2. Hence X>=1, Y=floor(log2(5^X))>=2X, Y<=a. In the original H2 e>=41, 8 does not divide e. The earlier adaptive-prefix record independently proves X>=16 and a>=37 (M/C, not a new K count). This report includes a separate small-X check for the proof below, not dependent on the entire X<=15 enumeration. Start ledger blob a64e9a7172ad8fff70358d34982fbbcc2bf7e59d; index 2fc67640c0391a84fd898e0c352604f87f082548. Integrated exact target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9b at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40. Previous no_unary_uncharged_half from UnaryArithmetic.lean (blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19, same commit) is used as established. Prior transfer-prefix verification bf6a586d37f964d4d5cdc581abac225c641e27a4 retrieved. Existing 22/72 and 66/293 counts not repeated as new results.

## 1. M: no negative borrowing in the half-factor budgets, both parities of e

Assume a=2s=4m+2 with s=2m+1 odd. Write the two coprime odd factors

    A_+=2^s+2^(m+1)+1,  A_-=2^s-2^(m+1)+1,
    A_+ A_-=2^a+1.

For m>=3 both exceed 25. Their ordinary-prime forests are nonempty and disjoint, by unique supply and the source-five cap. Define W_±=v5(A_±)+sum_(p in their forest)t_p and H_±=sum h_p. Then W_++W_-=X, H_++H_-=a-Y. Let R_±=A_±/2^s and U_±=2^(H_±-s)5^W_±=R_± F_±. Consequently U_+>1, U_- >= R_->1/2, U_+ U_-=T2<2.

Suppose U_-<1. Since U_->1/2, W_->=1 (a pure power of 2 cannot lie strictly between 1/2 and 1). Put w=W_-, j=s-H_->0. Then U_-=5^w/2^j, with j<1+log2(5^w)<1+3w and w<=X, so j<=3X. Let delta=1-U_->0. Since F_->=1, delta<=1-R_-=2^-m-2^-s<2^-m.

**Analytic reduction.** Use the multiplicative real-field form of Matveev, as stated in Theorem 2.1 of https://doi.org/10.1016/j.jnt.2020.05.005 and Theorem 1 of https://doi.org/10.1007/s11139-025-01306-0. Two positive rational algebraic numbers 2 and 5, degree 1, exponents -j,w nonzero, heights bounded by 1 and 2 respectively, B=3X. The linear form is nonzero by unique prime factorization. The constant in the natural logarithm bound is <1.4*30^5*32*2; converting to base 2 uses ln2>1/2. Taking C=2^33 dominates it. With ell=bitlength(3X), 1+ln B<=1+ell, hence

    delta > 2^(-C(1+ell)),
    m < C(1+ell), a < 2^35(1+ell)+2,
    X < 2^34(1+ell)+1, using 2X<=a.

If X>=2^40 and n=bitlength(X)>=41, ell<=n+2, while 2^(n-1)>=2^34(n+3)+1 (base n=41, then induction by doubling). Contradiction. Thus X<2^40, ell<=42, a<2^41. No bound on leaves, vertices, or e was used here.

**Exact rational reduction.** Let alpha=log2 5. Given w<=M, take a coprime rational p/q with q>M and |alpha-p/q|<1/(2Mq). Then for any integer j, |wp/q-j|>=1/q and so |w alpha-j|>1/(2q). Here z=j-w alpha is in (0,1), and 1-2^-z>=z/2 (concavity on [0,1]); hence delta>1/(4q). Combine with delta<2^-m. Verify the following rational approximations by the positive series ln((1+t)/(1-t))=2 sum_(k>=0)t^(2k+1)/(2k+1) and the strict remainder upper bound 2t^(2N+1)/((2N+1)(1-t^2)). Two independent arguments t=1/3,2/3 and t=1/3,1/9 with log5=2log2+log(5/4) are used. No floating point precision assumption.

| M | p | q | resulting m cap | a cap | X cap |
|---:|---:|---:|---:|---:|---:|
| 1099511627775 | 4332386572582 | 1865857337323 | 42 | 170 | 85 |
| 85 | 339 | 146 | 9 | 38 | 19 |
| 19 | 65 | 28 | 6 | 26 | 13 |

Now j=bitlength(5^w) since U_- is in (1/2,1). For w=1,...,13 exact evaluation gives delta>=3/128, attained w=3. Thus m<=5, a<=22. Including m<3 already gives a<=10. The implication U_-<1 => a<=22 holds under (E), a=2s, m>=3, without e>=41.

**Elimination of the small cases for H2.** One can use the earlier X>=16, a>=37 theorem. Independently, all a=2 mod4 with a<=22 were exactly factored: a=2,6,10,18,22 have X=1,1,2,3,4, respectively; a=14 reuses ordinary prime 3 (29 and 113 both supply it). For x=1,...,4 and b=2^v2(e) in {1,2,4}, repeat the earlier complete-prefix proof with trial division instead of probable-prime filters. Base forests of (5^b+1)/2 have h totals 2,4,6 and F0=4/3,16/13,320/313. The residual forest is nonempty for e>=41, with disjoint ordinary supply. Put T=2^(Y+1)/(5^x F0), L=T*5^41/(5^41+1); its final abundance lies in [L,T). If a prefix has abundance F<L, remaining h-budget H>0, and next prime p, then

    p > F/(T-F), p <= floor(H L/(L-F)).

The second bound follows from final F<=F(1+1/p)^H<=F/(1-H/p) for p>H, and is automatic for p<=H. Enumerate every integer in that interval, test primality by trial division and full factorization of p+1; ordinary children must be currently available roots. Base nodes prohibited, and for b=1 the remaining primes are 1 mod3 because 3 already supplied by base. At H=0 require F/(T-F) to be 5^e with correct branch, e>=41; a prefix F>=L,H>0 would be OPEN, not silently excluded. The two independent enumerators cover all 12 rows and find no OPEN or solution (11 prefixes, 8 extensions; max next-prime cap 95). This eliminates X<=4 for all H2, including even e. These rows are a fresh direct-trial verification of earlier results, not new exclusions. Thus in H2 with a=2s, a>=26 and m>=6, U_->=1.

**Strict positivity of both budgets.** Since U_+>1 and U_+U_-<2, each U is now <2. If W_+=0, U_+ is a power of 2 >1 and hence >=2, contradiction. If W_-=0, then U_-=1, H_-=s. The minus half is 5-free, every vertex in it has t=0, and the existing no_unary_uncharged_half theorem gives at least two leaves (one leaf would mean one ordinary root and unary closure of that half). A leaf p=2^h-1 has 1+1/p<=F_-=1/R_-, so 2^-h<=1-R_-<2^-m, h>=m+1. Two such leaves cost at least 2m+2>s=H_-, contradiction. Thus W_+,W_->=1. Unique prime factorization now excludes U_-=1. Both U_± lie strictly between 1 and 2.

## 2. M: exact no-carry criterion and infinite excluded transfer family

For k>=1 write y(k)=floor(k alpha), f(k)=k alpha-y(k), alpha=log2 5. Both f(k) and any difference f(k)-f(j), k!=j, are nonzero, by irrationality. From the strict bracket above,

    U_±=5^W_± / 2^y(W_±),
    H_±=s-y(W_±).

Then y(W_+)+y(W_-)=Y=y(X), so **f(X)=f(W_+)+f(W_-)**, with W_±>=1 and sum X. In particular f(X)>f(W_±). Conversely a positive no-carry split of X exists exactly when some 1<=k<X satisfies f(k)<f(X) (the fractional part of (X-k)alpha is then f(X)-f(k)). Therefore if X is a strict lower record of f(k), it is impossible for original H2 with a=2 mod4, independently of both leaf counts, K, and the parity of e. Odd e automatically has a=2 mod4 by earlier K01. Since alpha is irrational, positive fractional parts approach 0: by the pigeonhole principle some multiple has distance to the nearest integer <epsilon; if its fractional part is 1-eta, multiply by floor(1/eta) to get a positive fractional part <eta. Thus infinitely many strict lower records exist. This is a sparse infinite excluded family, NOT an upper bound on all X or a. In conjunction with the earlier X>=16, X=16 is excluded in this branch, so X>=17, Y>=39, a>=42. These are necessary lower bounds, not a claim of a new global small-a classification.

Exact record list for X<=50000: 1,4,7,10,13,16,19,22,25,28,87,146,789,1432,2075,2718,3361,4004,12655,33961. The proof applies to all later records, not just this list. Example nonrecord X=17 admits 4+13 (y(4)+y(13)=y(17)); this is only a split of integers, not a solution. The set of record values is sparse (do not infer a finite number of remaining X).

## 3. M: independent-of-leaf-count charged budget bound for odd e

Now assume odd e in H2. Established 5 does not divide s, v5(2^a+1)=1, 3 is a root of D5, all other ordinary primes are 1 mod3. Write Wc for the budget of the half divisible by 5, and Wu for the other. Since T5>4/3, T2<3/2. By no carry, U_c=5^Wc/2^y(Wc)<3/2. Wc=2,3 are impossible (25/16,125/64 exceed 3/2). We prove Wc!=1 for any number of leaves. If Wc=1, all ordinary vertices of its half are pure (t=0), and h is odd by the equation modulo 3. Every leaf is a Mersenne prime 2^h-1, h>=3 odd. Thus leaves other than 7,31,127 have h>=13: h=9 gives 511=7*73, h=11 gives 2047=23*89. The product over high leaves of (p+1)/(p-1) is at most

    1/(1-sum_(h>=13,odd) 2^(1-h)) = 3072/3071 = V,

using prod(1-x_i)>=1-sum x_i. Each leaf exponent occurs at most once by distinct prime supply.

**Path bound.** Choose one child of each internal vertex, partitioning the forest into upward paths starting at leaves. Along a path p_next+1>=2p, so the product from p0 through the path is <=(p0+1)/(p0-1) by telescoping: (p_next+1)/p_next <= [(p_next-1)/p_next]*[p/(p-1)]. For a continuation whose first vertex is >=r, its product is <=(r+1)/(r-1). Empty continuation is also covered. If a specified unary parent exists, that parent and its child necessarily belong to the same path.

For m>=16, no carry forces target F_c=(5/4)/R_c in the interval

    L=2147483648/1718013133 <= F_c <= H=16384/13107,

since 1-2^-16 <= R_c <= 1+2^-16+2^-33.

Split into exhaustive cases:

1. **13 absent.** If 7 occurs, the next parent on its path, if any, is >=223. Unary h=1 yields excluded 13, h=3 yields composite 55, h>=5 yields >=223. A branching parent has another child >=19 (ordinary distinct, 1 mod3, 13 absent), so >=265. All other leaf paths have h>=5. If 7 is absent as well, the bound remains safe after multiplying by the hypothetical 7 path bound. Thus F_c<=(8/7)(224/222)(16/15)(64/63)V=134217728/107377515<L. Contradiction. Hence 13 and its unique child 7 occur.
2. **31 present.** F_c>=(16/13)(32/31)=512/403>H. Hence 31 is absent.
3. **103 and 127 present.** Since 103 has sole ordinary child 13, F_c>=(128/103)(128/127)=16384/13081>H.
4. **103 present, 127 absent.** The path 7,13,103 can continue only at >=823: unary h=1 gives composite 205, h>=3 yields >=823; branching has another subtree whose leaves are all >=8191. All other leaf paths belong to high leaves. Thus F_c<=(128/103)(824/822)V=524288/420727<L.
5. **103 absent, 13 present, 31 absent.** The continuation above 13 starts at >=1663: unary h=1,3,5 gives 25, excluded 103, composite 415; h>=7 yields >=1663. Branching has other subtree leaf >=127 so also satisfies this bound. If 127 occurs, its continuation starts at >=3301: unary h=1,3 gives composite 253,1015, h>=5 yields >=4063; branching cannot take 7 as another child since 13 already supplies it, so another child >=13 gives >=3301. If 127 absent, overcounting its hypothetical path is safe. Thus F_c<=(16/13)(1664/1662)(128/127)(3302/3300)V=872415232/701800275<L.

All five comparisons are verified by exact integer cross products. This proves Wc!=1 when m>=16. For 3<=m<16, odd s=2m+1 with 5 not dividing s gives 11 cases. Trial factorization of the entire charged half and its descendants shows either repeated ordinary supply, presence of 3, or Wc>1. Smaller m already excluded by the low-X argument. Therefore

    **Wc>=4, Wu>=1** for every original H2 with odd e, without any leaf upper bound.

This is distinct from the previous Wc>=17 under charged one-leaf hypothesis. Do not replace that stronger restricted bound by 4. Neither result is an upper bound on Wc or X.

## 4. C/P/O and reproduction

`python audit.py > result.json; python verify.py result.json > verification.json`. Both audit executions byte-identical. Exact test counts: 3 rational approximations each checked by two logarithm intervals; 250,992 relaxed small-m borrow pairs; 50,000 exact record comparisons; 1,999,000 ordered splits (999,730 no-carry); 6 small binary source closures; 12 low-X branch rows (11 prefixes, 165 integer next-label scans, 8 prime extensions); 5 pure-gap rational comparisons and 11 small charged closures. Independent verifier uses a different logarithm series, fixed integer interval record comparison, prime sieve trial-factor closures, cross products, and subset/smooth-label enumeration for small-X rows. Existing low-transfer 12 rows also rerun from prior archive and compared with its independent verifier. Finite regressions validate computations, not Matveev, the all-forest path argument, or a Lean kernel proof.

Lean/lake were not found in runtime. Six elementary Lean candidates (floor identity and five rational comparisons) remain P, no axiom audit or kernel acceptance; no extra axioms or sorry. Original H2 and R2 children remain O. The new no-carry condition holds for both e parities only in a=2 mod4; it does not cover a odd or 4|a. Even the odd-e branch has infinitely many decomposable transfer values. Next investigate whether the two normalized half budgets can both have prescribed values in disjoint prime forests, and pursue a uniform upper bound rather than only enlarging finite exclusion thresholds. No assignment, lease, beat/note, or official submission changed.
