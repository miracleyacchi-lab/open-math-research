# Nonvacuous true critical lower families for the arbitrary-a mixed allocation theorem

30 December 2026 JST. Arithmetic corollary conditional on independent acceptance of `AOP-2-ArbitraryFirstAxis-MixedNonintegerDegree-ReservedQ-Actual-FullRank-AllocationGate.md`. No new rank geometry and no finite format scan. Exhibits infinite actual noninteger critical-floor families satisfying all its gates; not merely a high-rank overshoot.

Fix coprime integers n,A≥2, put a=n+A, d=a-n-2=A-2. Choose integer ℓ≥1 with
    ℓ < (A-1)(n-1),
    D=n-1+ℓ, gcd(D,A)=1, nD≥A-1.
These are explicit choices; e.g. n odd≥3, A=2, ℓ=1 works. There are many arbitrary-a choices, but no blanket existence assertion for every n,A in this note. Set
    h=Aℓ-1>0, K=n(D+A-1)=n(a-2+ℓ).
Let b=h+D t for sufficiently large positive integers t solving
    nD t+(n+1)h+K ≡ 0 (mod A).
Since gcd(n,A)=gcd(D,A)=1 this is one nonempty progression of t. Define
    r=n b+h,  c=(n b+h+K)/A.
Then c integer and h<b. r/b=n+h/b strictly noninteger for b>h. The actual dimensions satisfy b,c≤r for large b, n≤a−2 and d≥0. K=(a-n)c-r by definition, 0<K<c and c≥K(d+2)=K A eventually. Also Dloc=K-n(d+1)=nD>0 and K≥(n+1)(d+1) exactly because nD≥A−1.

Let Z=b-h (number low groups); Z=D t. The low donor count L0=Z(n-1)/D=t(n-1) is integer, L0≥n,D≤Z−1 for large t. Strict reserve inequality
    n L0 = n(n-1)(b-h)/D ≥ c-K
holds eventually because left leading coefficient in b is n(n-1)/D strictly greater than n/A (the right leading coefficient), equivalent to ℓ<(A-1)(n-1). The remaining high-donor count Z-L0=Zℓ/D. Split it into h balanced integer pool counts differing at most1. Each pool size grows and is therefore ≥(n+1)(a-2), while its residual capacity M_H·nD-(n+1)(a-2) exceeds c-K eventually: its leading coefficient is nℓ/h, strictly >n/A since h=Aℓ−1. Thus same-sign lower pool gate, and all allocation hypotheses hold for sufficiently large t in the congruence progression.

Finally this r is the TRUE FLOOR of abc/(a+b+c-2), not an approximate rank:
    abc-r(a+b+c-2)
      = bK-hc-r(a-2)
      = b nℓ-h(c+a-2)
      = (n/A)b - h[(h+K)/A+(a-2)].
It is positive eventually. Its leading coefficient n/A is strictly below that of the denominator a+b+c-2, which is 1+n/A. Thus for large b,
    0 < abc-r(a+b+c-2) < a+b+c-2
and r=floor(abc/(a+b+c-2)). The genuine full-rank theorem under the stated allocation gates would therefore prove this exact critical floor for the entire infinite compatible progression. In particular it is not restricted to integer r/b. Example n odd≥3,A=2,ℓ=1 gives h=1,D=n,K=n(n+1), b=1+2n t, c=(n b+1+n(n+1))/2 integer, all sufficiently large t.

For arbitrary other templates the allocation theorem's true critical arithmetic still needs checking; this note claims only the explicitly constructed infinite families.
