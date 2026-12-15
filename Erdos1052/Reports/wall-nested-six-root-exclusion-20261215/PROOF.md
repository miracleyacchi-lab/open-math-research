# Absolute exclusion for Wall-nested extensions with at most six new source roots
2026-12-15 JST. Paper proof for an unbounded structural subfamily; not a proof of unrestricted H2. The signed-factor method is inherited from signed-leaf-budget-20261212; the application to the Wall core, explicit excluded divisors and transfer interval are combined here. No worldwide priority claim.

## Statement and setting
Assume exact single-five unitary perfection
(2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p,
where a,e>=1 and P is a finite set of distinct odd primes outside 5. Suppose a=18u,e=4v with positive odd u,v. Let R2' and R5' count the distinct ordinary primes dividing the two respective integer quotients (2^a+1)/(2^18+1) and (5^e+1)/(5^4+1). Put R'=R2'+R5'. The main theorem is that R'<=6 implies a=18,e=4 and the original Wall number. Thus this subfamily has the absolute bound a<=18 and contains no literal H2 candidate (e>=41). It places no limit on the depth, charge, total vertex count, or labels of the added forests. R'<=6 is an additional structural premise, not proved for general H2.

## 1. Fixed core and forbidden divisors
2^18+1=5*13*37*109, 5^4+1=2*313. Their intrinsic ordinary closures are P0={3,7,11,13,19,37,79,109,157,313}. Every ordinary prime has a unique supplier of multiplicity one by the exact balance. The old sources divide the new sources by odd-quotient divisibility. Thus P0 and its intrinsic suppliers are present in any extension; no new supplier can supply an old ordinary prime. The old two sources and P0 have exact balance (verified by multiplication), and the extra ordinary forest consists of complete disjoint trees belonging to the two source quotients. Each added prime occurs only once. In particular all added ordinary labels are 1 mod3, since 3 is already supplied by 11.

If 3|u, then a/54 is odd. The prime 279073 divides 2^54+1; its row supplies prime 139537, whose successor supplies 7. But 7 is already supplied by 13. If 5|u, 41|2^10+1 supplies 7. If 7|u, 29|2^14+1 supplies 3. If 11|u, 2113|2^22+1 supplies 7. In each case the listed source exponent odd-quotient divides a. If 13|u, 78 odd-quotient divides a, and 13^2|2^78+1, impossible. All displayed prime/divisibility assertions are checked exactly by check.py. Hence gcd(u,15015)=1. In particular every prime factor of u is >=17. These elementary source obstructions overlap earlier divisibility screens; no global priority is claimed.

If u=1, dyadic valuation of the exact balance gives sum_{p in P}v2(p+1)=a=18. The old P0 already uses all 18, leaving no new ordinary vertices. Five valuation gives e=4 because 5^e+1 contains no factor 5 and a is fixed. Thus v=1.

## 2. Signed packet count for arbitrary u
Let A_k^s=2^k+s*2^((k+1)/2)+1 for positive odd k and s in {-1,1}, and chi(t)=1 for t=1,7 mod8 and -1 otherwise. A_k^- A_k^+=4^k+1, and their gcd is one since their difference is a power of two. For odd t, A_k^s divides A_(kt)^(s chi(t)). Indeed set U=2^k,V=2^((k+1)/2) modulo A_k^s, then U^2=-1 and sV=-(U+1). The expression U^t+s chi(t) V U^((t-1)/2)+1 vanishes in each of the four odd residue classes modulo 8. These identities include k=1 and A_1^-=1.

For odd d>1 put
B_d^s = prod_{j|d} (A_(d/j)^(s chi(j)))^mu(j).
The signed transport implies that all numerator and denominator factors belong to A_d^s, whereas the corresponding factors for the opposite sign belong to coprime A_d^(-s). The product B_d^+ B_d^- equals Phi_(2d)(4), by the ordinary cyclotomic Mobius formula. Since this is an integer, the separated prime valuations in each B are nonnegative. Thus both B are positive integers.

A_k^s/2^k lies in [1/2,5/2]. For rho=omega(d)>=1, the 2^rho nonzero Mobius terms are equally divided between numerator and denominator. Consequently
B_d^s >= 2^phi(d) / 5^(2^(rho-1)).
If d|9u and d does not divide 9, then d has a prime factor q>=17. The totient product gives phi(d)>=16*2^(rho-1), so both signed factors exceed one. Also v5(2^a+1)=1 by LTE since a=18u and 5 does not divide u, and the old source already supplies this sole direct 5. Thus none of the new packets contains 5. Each signed factor has an ordinary prime divisor; uniqueness makes all these roots distinct even across different d. There are tau(9u)-tau(9)=3(tau(u)-1) new d. Hence
R2' >= 6(tau(u)-1).
This is a direct-root count, not a leaf or total-vertex bound.

For the five source write the quotient (5^(4v)+1)/(5^4+1)=prod_{d|v,d>1}Phi_(2d)(5^4). Each factor is odd, coprime to 5, and >1 (its complex-root factors have absolute value >=5^4-1). Unique ordinary supply gives R5'>=tau(v)-1. Therefore
R' >= 6(tau(u)-1)+tau(v)-1.                         (A)

## 3. No extension with v=1
If e=4, the old source and old rows already supply all four factors of 5, so every additional row is pure (zero 5-charge). Assume u>1 and select prime q|u (q>=17). The new binary packet d=3q has normalized value
f=Phi_(6q)(4)/4^(2(q-1))=(1+4^(-3q))(1+4^-1)/[(1+4^-3)(1+4^-q)].
The inequalities (5/4)/(65/64)^2>1 and 1+4^(-3q)<1+4^-q give 1<f<5/4. For any complete packet forest with total zero 5-charge, exact ordinary cancellation says its root product times its abundance F is a power of two. Thus f F is also a power of two.

On the other hand, the ratio of exact full abundance equations gives total extra ordinary abundance
Fextra=T/[(1+2^-a)(1+5^-e)] < T=(1+2^-18)(1+5^-4) < 8/5.
Therefore 1<f F<2, impossible. Hence v=1 implies u=1. Combined with Section 1, every genuine extension distinct from Wall has u,v>1. Equation (A) then yields R'>=7. This proves the theorem, including arbitrary large exponents and arbitrary large trees. With R'<=6, the one remaining solution is the known Wall UPN; all literal H2 candidates in this structural subfamily are excluded. Neither the global hypothesis R'<=6 nor a global upper bound on a is proved.

## 4. Nonroot witnesses and transfer interval
The preceding wall-extension-leaf-witness-20261215 report proves every genuine extension with u,v>1 has at least one added leaf in {1249,1279,1999}, using a finite rational certificate plus an infinite geometric tail. Since u>1 and v>1 we have a>=54,e>=44 as required there. Its checker was rerun in this turn (leaf_replay.log).

Exact orders (ord_p(2),ord_p(5)) are (156,624),(639,639),(333,999) respectively. The latter two leaves cannot be source roots because both orders are odd. For 1249 to be a binary root would require 78 odd-quotient dividing a, so 13|u, excluded. For 1249 to be a five root would require v2(ord_1249(5))=v2(e)+1=3, but v2(624)=4. Hence every such witness leaf is a nonroot; the extension has >=8 new ordinary vertices. Equation (A) also shows that exactly seven added roots implies u,v both primes, and every signed binary factor and the single five quotient is an ordinary prime. This is a necessary boundary shape, not an existence claim or exclusion of seven roots.

For the binary forest define X=v5(2^a+1)+sum_B v5(p+1), and Y=sum_{C}v2(p+1) for the five forest. The original core has X=3,Y=6. Exact cancellation gives T2=(1+2^-a)F_B=5^X/2^Y and T5=(1+5^-e)F_C=2/T2, both >1 and <2. A genuine extension has Y>6 (its five quotient is nonempty) and X>=3 by nonnegative new supply. Put k=X-3,j=Y-6. The ratios of group abundances imply
  2^18/(2^18+1) < 5^k/2^j < 626/625.
Since j>=1, k cannot be zero. For 1<=k<=145 check.py proves that neither j=floor(log2(5^k)) nor j=floor(log2(5^k))+1 is in the interval; all other integers j are excluded by the endpoints lying strictly between 1/2 and 2. The first interval pair is (k,j)=(146,339). Thus X>=149 and Y>=345, using Y=floor(log2 5^X). This is a finite exact computation proving an unbounded necessary condition, not an upper bound. The pair (146,339) satisfies only the interval, not the full source equations.

## 5. Verification and limitations
Standard-library check.py twice byte-identical (416 signed transports, 27 signed packets, exact prime and order assertions, 145 transfer interval exclusions). The all-size proof is Sections 1-3; the finite tests are regressions only. The preceding all-size witness checker independently replayed in this turn. The original goal of excluding arbitrary Wall extensions without bounding R' was not achieved; larger-root configurations, migration of fixed leaves to large roots, all other H2 branches, and the original Erdős problem remain unresolved. No new Lean, kernel check, official submission or node closure. No complete archive or priority audit.
Sources: exact archived H2 at Reports/h2-further-proof-20261207/TARGET_H2.txt; signed-leaf-budget-20261212/PROOF.md; wall-extension-leaf-witness-20261215/PROOF.md; Wall, The Fifth Unitary Perfect Number, DOI 10.4153/CMB-1975-021-9; https://www.erdosproblems.com/1052. Direct H2 page inaccessible in this turn, so use archived literal definition rather than claiming live verification.