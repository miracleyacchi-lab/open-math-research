# Additional Fermat-level exclusions, 2026-12-05 JST

Status M/C, original H2 OPEN. Starting ledger blob e50d242d75a1943b64aba7d74bf5303be91a3d67; exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Related legacy 29-class exact certificates blob 3347391121c348771f1e5d4b249e0749e30fd396, Fermat root rigidity blob 5f909eeee28f3156cf458644ec3ee50586e2a670 and fermat-order README blob 7758bd37dc91dbc4e38b80fe5fb4e9faa47d3e95 reviewed. The current ledger and relevant archive index/sections were checked, not a complete line-by-line reproof of every archive or literature-wide priority claim.

## Mathematical theorem

For all positive integers a,e and finite sets P of distinct primes outside {2,5}, suppose
(2^a+1)(5^e+1) prod_{p in P}(p+1)=2^{a+1}5^e prod_{p in P}p.
Then k=v2(a) is NOT any of the following 66 values (all greater than 32):

36,37,38,39,40,42,43,48,52,55,58,61,62,63,64,65,66,71,72,73,75,77,81,83,86,88,90,91,93,94,96,99,103,107,116,117,118,122,125,132,133,142,144,146,147,150,164,166,178,184,195,201,205,207,215,228,230,232,250,251,256,259,267,268,274,275.

Proof: a=2^k u with u positive odd, hence F_k=2^(2^k)+1 divides 2^a+1. The right-hand valuation at any ordinary prime q != 2,5 is at most one. Consequently every ordinary prime divisor of a source is in P and every ordinary prime divisor of p+1 for p in P is in P. Each certified root p satisfies 2^(2^k)=-1 mod p. Follow certified edges p->q where q divides p+1. All visited ordinary primes belong to P. Each terminal certificate is either q^2 divides p+1 for a visited p, or q divides both p+1 and r+1 for distinct visited p,r. Both contradict valuation <=1. This is an all-a, all-e consequence, not testing bounded a or e. It does not change the upstream H2 statement.

Example k=36: p=2748779069441, r=1033434552359452673, both prime divisors of F_36 and both -1 mod 3. Thus 3^2 divides the left-hand side. Example k=37: p=701179711390136401921 divides F_37, q=84706487 divides p+1, and 9 divides q+1. Primality and divisibility certified in the attached payload.

## Exact verification

Run python verify.py (without -O). The compressed JSON has SHA256 7ae75da97a7b12df69150845e68ac8f46b02200f0ea92521f96f05304d3f2fc9 after decompression. It contains 66 cases, 69 root occurrences, 69 edges, 143 distinct certified primes, 75 Pocklington certificates and 68 complete trial-division checks. 35 terminal square obstructions and 31 two-parent obstructions. Two local exact Python replays and an independently implemented Node BigInt replay succeeded, all counts agree. The GitHub payload and standard-library replay source were read back exactly. The connector did not run them remotely. SymPy factorint/isprime were used ONLY for discovery; the final certificate uses no probable-prime assumption. Initial discovery hit a factor-cache ValueError, handled by treating the unresolved cofactor as unknown; final exact check does not depend on that code.

Pocklington verification: distinct certified primes q with q^v dividing n-1, F=prod q^v, F^2>n, each witness w satisfies w^(n-1)=1 mod n and gcd(w^((n-1)/q)-1,n)=1. For any prime d|n, the multiplicative order of w mod d divides n-1 but not (n-1)/q; hence q^v divides d-1. Thus F divides d-1 and d>sqrt(n). A composite n has a prime divisor <=sqrt(n), contradiction. Trial leaves use all divisors through floor(sqrt(n)).

## Three partial exclusions among the four unresolved tested levels

In the same balance with 8 not dividing e, k>=2 forces e even: F_k=2 mod 3, so some ordinary prime divisor p of F_k is 2 mod 3 (F_k is 5-free), forcing 3|p+1, incompatible with 3|5^e+1 for odd e.

For k=160 and 226, e=4 mod 8 is impossible; for k=172, e=2 mod 4 is impossible. In each case p=c*2^m+1 divides F_k, and q divides p+1:
(k,c,m,w,q) = (160,43390164659167,164,3,79), (172,20569603303,174,3,13), (226,15,229,7,79).
Exact checks: 2^(2m)>p, w^((p-1)/2)=-1 mod p, 2^(2^k)=-1 mod p, q|p+1. The first two are a Pocklington certificate with F=2^m. If e=4 mod8, 313 divides 5^e+1, 157 divides 314, 79 divides 158; therefore 79 is supplied by 157 and by p (p !=157). If e=2 mod4, 13 divides 5^e+1 directly, but p+1 supplies 13 again. All small primes checked by complete trial division. These 3 partial exclusions are NOT counted in the 66 complete classes.

## Limits / provenance

70 tested levels with supplied known factors from 36 through 275; 160,172,226,255 not completely excluded by this run. No implication for indices lacking known factors or not tested. v2(a)=20,24,33,34,35 and unrestricted large residual indices remain, as do a odd and a=2 mod4. No absolute a/e/X bound; no completion percentage increase. No Lean compilation in this session, no new K, no official checker, assignment, or formal submission.

Sources: https://www.fermatsearch.org/factors/faclist.php (known factor inputs, not assumed prime by verifier); https://www.erdosproblems.com/1052; Subbarao-Warren, DOI 10.4153/CMB-1966-018-4; Wall, DOI 10.4153/CMB-1975-021-9; Graham, DOI 10.1080/00150517.1989.12429544; Maciejewski, https://arxiv.org/abs/2605.20475 (abstract; bounded box and auxiliary thinness, not used as theorem here); legacy exact exclusion certificate cited above.
