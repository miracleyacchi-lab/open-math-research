# Disjoint supplier obstructions at a=54 mod 108; closed 18-core (2026-12-15 JST)

Status: paper proof (M) + two executed independent exact arithmetic checks (C). No Lean/kernel/checker or official closure. Targeted archive review, not a claim of global priority. Starting research main 35a5401a4526f86daa0825e0c600cfeecbf1c792. Official target: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; reduction PR https://github.com/lefttosolve2/open-math-agents/pull/169273 .

## 1. Any unitary perfect number: two distinct repeated odd bases are forced

Let n be unitary perfect, a=v2(n), R={odd primes p: v_p(n)>=2}. Exact balance prod(p^f+1)=2n implies every odd prime occurring on the left occurs in n; an ordinary prime (exponent one) receives exactly one occurrence on the left. A prime with odd positive exponent f has p+1 | p^f+1.

If a=54 mod 108 then 2^54+1 divides 2^a+1. The exact factorization is
2^54+1=5*13*37*109*246241*279073.
All displayed factors are prime. Put A={246241,123121,61561,30781,15391}, B={279073,139537}, C={9967,89,3}. The successive entries of A in that order satisfy p+1=2*next, and 15392=32*13*37. Also 279074=2*139537, 139538=2*7*9967, 9968=16*7*89, 90=2*3^2*5, 14=2*7. Each displayed odd label is prime.

Consequently R must meet each of these five sets:
H1=A union {13}; H2=A union {37}; H3=B union {7,13}; H4=B union {9967,7}; H5=B union C.
Indeed if H1 or H2 consisted only of ordinary primes once reached, descent from root246241 supplies 13 or37 a second time, in addition to the binary source. If H3 is ordinary, descent from root279073 supplies 7 through139537, and root13 also supplies7. If H4 is ordinary, 139537 and9967 both supply7. If H5 is ordinary, descent reaches89, whose numerator contains 3^2. These contradictions use exact multiplicity; all vertices on the relevant paths are forced into n inductively if no repeated base is encountered. No assumption about primes outside the displayed sets.

H1 and H5 are disjoint and avoid5; hence |R\{5}|>=2 and sum_{p in R\{5}}1/p >=1/246241+1/279073 > 7/1000000. Thus this entire infinite residue class is impossible whenever at most one non-5 odd prime repeats, including every single-repeated-odd-base UPN and the exact original H2, without assuming any parity of e.

If exactly two non-5 odd bases repeat, one must be in A: otherwise H1,H2 demand both13,37, leaving nothing for H5. The other must meet H3 and H5, whose intersection is B. Conversely A x B hits all five sets (a necessary condition only). Both selected repeated bases must have even exponents: if the A base has odd exponent, p+1 still divides its numerator and the whole A path propagates to the ordinary 13 and37, contradicting direct supply. If the B base has odd exponent, the path to 7 still propagates, contradicting supply by the ordinary13. This holds whether 5 repeats or not.

General certificate principle: for any prime-power source b^f and fixed odd-divisor relation f/k odd, any prime factors of b^k+1 are forced. A finite directed descent witness made of ordinary-prime edges p+1 and terminating in duplicate supply or square divisibility gives a hitting-set constraint on R, consisting of all odd primes required ordinary in that witness. Pairwise disjoint such sets force distinct repeated bases, and their reciprocal maxima give additive lower bounds on the reciprocal sum. The principle does not presume a bound on R, its values, or on other branches. It is not asserted that a covering family exists for every a.

## 2. Exact fifth-number core when a=18 mod 36, sole repeated odd base 5

Now suppose n=2^a 5^e prod_{p in P}p is UPN, P distinct ordinary odd primes other than5, a=18m with m odd positive. Then 2^18+1=5*13*37*109 divides its binary numerator. Thus 13->7, 37->19, 109->11->3 (arrows parent to child) are compulsory. If e odd, 5^e+1 supplies3 again; if e=2 mod4, it supplies13 again. Therefore 4|e. The result of section1 gives 3 not dividing m. If 5|m, 2^10+1=25*41 divides 2^a+1 and41 supplies7 again (also3). Hence gcd(m,15)=1. These statements apply also to the 8|e sibling.

Write e=b u, b=2^{v2(e)}, u odd. The binary numerator is prod_{d|9m} Phi_{2d}(4). The factors d=1,3,9 are 5,13,37*109. By LTE v5(2^a+1)=1 since 5 does not divide m. Every other factor is >1 (product of distances from x=4 to primitive roots of unity) and consists entirely of ordinary primes, and the factors have disjoint prime supports by exact multiplicity. Since gcd(m,3)=1, the remaining factor count is 3*tau(m)-3, so the number of binary ordinary roots is at least 3*tau(m). The five numerator is prod_{d|u} Phi_{2d}(5^b), after removing its single factor 2 from d=1. The remaining base factor is (5^b+1)/2>1, every other factor >1, all odd factors ordinary and disjoint. Thus there are at least tau(u) five roots. Root subtrees are mutually disjoint, finite and each has a leaf. Therefore

L >= 3*tau(m)+tau(u).

For the exact original H2, 8 does not divide e, so e=4u, u odd>=11. The factor 5^4+1=2*313 supplies 313->157->79. The ten ordinary primes P0={3,7,11,13,19,37,79,109,157,313} are therefore forced, with fixed, closed, disjoint subtrees rooted at 13,37,109,313, four leaves. Every P0 vertex already has its unique supplier and its ordinary children are entirely in P0; no ordinary edge connects P0 to the residual forest. Exact sums over P0 of v2(p+1), v5(p+1) are 18,3. Total ordinary v2 sum is a since v2(5^e+1)=1 and 2^a+1 odd. If m=1, this exhausts the ordinary budget; no residual ordinary prime is possible. Exact v5 balance then gives e=1+3=4, contradicting e>=41. Hence m>1, u>1, so L>=8. If L=8, tau(m)=tau(u)=2, so m,u are odd primes, and every extra cyclotomic factor has exactly one ordinary root and every root subtree is a path. This does not assert those paths exist.

The residual abundance identity is exact:
prod_{p in P\P0}(1+1/p) = ((1+2^-18)*(1+5^-4))/((1+2^-a)*(1+5^-e)).
The residual v2 budget is a-18 and the residual v5 budget is e-4. This holds for arbitrarily large a,e and arbitrarily many vertices. It isolates a closed core rather than assuming an unexplored suffix finite with a uniform bound. The root count proves no such H2 solution can have L<=7; it does not bound L above or a absolutely.

## 3. Verification and limitations

check.py and independent.js each ran twice, output matched byte-for-byte; 21 prime checks, 10 minimum two-element hitting sets (A x B), exact source and child factorizations, core valuation and abundance identities. Output SHA256 d595bec8149c87003d0c00854f0ff67a9769bca2a907debad01a611c7f61c2b1. Python SHA256 cb1bac9fe4875321197215487aa044b2e125b2110e4ad81032695b645ddc9632; JS SHA256 49cec3db222c91b0e77f1ddfc1ffbd97b3fc0df9d6a6e972f9b6a5de5ec994f7. The finite checks are certificates of algebraic identities and primality, not an exponent search. No external theorem beyond elementary prime factorization, cyclotomic factorization and LTE. No absolute bound on a,e,L,K, no proof of official R2.H1/R2.H2, no official node closed. All branches other than the excluded residue classes remain to be analyzed. Prior relevant reports: recursive-descendant-constraints-20261214, opposite-parity-root-exclusion-20261214, even-five-forced-supplier-20261215. Graham 1989 https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf . This immutable small report is a ledger entry (large shared LEDGER.md not rewritten).
