# Erdős 1052 — signed divisor chains and the composite odd-part cap

2026-12-02 JST. M = paper proof; C = executed exact integer/rational checks; O = open. Original H2 unchanged. No new Lean kernel verification. Starting shared ledger `7477664aa70abdfff37ce11a13574570265abe82`, index `f0a47c56838072f5e4552ef33503f91536e0be74`. Read the exact target `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`, UnaryArithmetic `cd9a2c6d7deea2813e68b4f448edbfcddf981b19`, integrated verification `ee24362a12ed5cbbbe79c43cde056f109b5d0f9b` at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40. Prior group-no-carry archive checksum manifest passed; its paper was read. Latest discrete_transfer_prefix README blob `6726b18b774e28d05c9b7ca95770c9b64de0f6fe` reports X=17,18 excluded and X=19 excluded by prior record theorem; hence X>=20. Those earlier computations are not rerun here. The fixed X=17 examples in group_no_carry are obsolete, not new surviving branches. No historical priority claimed for signed factor transport or no-carry arithmetic.

## 1. Scope

Positive exact balance (E), distinct ordinary primes P excluding 2,5:

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.

Use the established complete disjoint unique-supplier forests D2,D5. Write h=v2(p+1), t=v5(p+1), X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h. Then T=5^X/2^Y=(1+2^-a)F(D2), 1<T<2, Y=floor(log2(5^X)), sum_D2 h=a-Y. X>=1, Y>=2. F(S)=prod_(p in S)(1+1/p). In this report a=2s, s odd. No restriction on parity of e or on leaves, internal exceptions, root count, or sizes. H2's existing source/closure results are used, not re-proved in Lean. Define l(w)=floor(log2(5^w)), R2(X)=maximum number of positive integer parts w_i of X satisfying sum_i l(w_i)=Y.

## 2. Signed divisor-chain theorem (M)

For each positive odd r and eta in {+1,-1}, put A_r^eta=2^r+eta*2^((r+1)/2)+1. A_r^+ A_r^-=2^(2r)+1. Both factors are odd and coprime (difference is a power of 2). For odd k, chi(k)=+1 for k=1,7 mod8 and -1 for k=3,5 mod8. Then

    A_r^eta divides A_(rk)^(eta chi(k)).

Proof: modulo A_r^eta write x=2^r,y=2^((r+1)/2), so x^2=-1 and x+eta*y+1=0. The numerator is x^k+eta*chi(k)*y*x^((k-1)/2)+1. For k=1,5 mod8 it reduces to x+eta*y+1; for k=3,7 to -x-eta*y*x+1=0. This reuses the earlier signed transport, but is now applied to a possibly non-coprime divisor chain, not a coprime block decomposition.

Take ANY chain r0|r1|...|rl=s with strict steps, r0>=2Y+3. Each step factor k=r_(i+1)/r_i is odd >=3, not necessarily prime. Partition the whole source into the two base halves A_r0^+ and A_r0^- and the two integer quotients

    B_(r,k)^eta = A_(rk)^(eta chi(k))/A_r^eta

at every step. All quotients >1, e.g. the smaller numerator half exceeds the larger denominator half for r>=3,k>=3. Product of all factors equals 2^(2s)+1. Ordinary root supports and complete descendant forests of the factors are pairwise disjoint by exact balance and unique supply. Factors can share only 5, whose source valuations add. Normalize a factor Q as R=Q/2^d, d=r0 for base halves, d=r(k-1) for quotients. For each factor let W=v5(Q)+sum t of its forest, H=sum h, F the forest ratio. Exact cancellation gives U=RF=2^(H-d)5^W. The total sum W is X, sum d=2s=a, product U=T.

Let delta=2^(-Y-1), x=2^(-(r-1)/2)<=delta<=1/8, and y=2^(-(rk-1)/2)<=x^3/2. Normalized base halves are 1+eta*x+x^2/2. Normalized quotients are

    R_eta = (1+eta*chi(k)*y+y^2/2)/(1+eta*x+x^2/2).

They all satisfy 1-delta<R<1/(1-delta). For the base use 1-x<1±x+x^2/2<1/(1-x). For the quotients, (1-x)(1+x+x^2/2)=1-x^2/2-x^3/2<1-y+y^2/2, giving the strict lower bound. Also (1-x)(1+y+y^2/2)<1-x+x^2/2 because y+y^2/2<=x^3/2+x^6/8<x^2/2. This gives the strict upper bound. The quotient with denominator minus (eta=-1) has R>1, since 1-y>1-x+x^2/2. The other has R<1. No upper bound on k, r, e or prime labels is used.

Since F>=1, U>1-delta. If 0<U<1, for 0<=W<=X its largest possible value is 5^W/2^(l(W)+1), at distance at least 2^(-l(W)-1)>=delta below 1. Contradiction. Since F<=F(D2)<T<=2-2^(-Y)=2(1-delta), the bracket gives U<2. Thus 1<=U<2. If W=0 then U=1; if W>0 then U>1 by unique factorization, and H-d=-l(W). Every positive W contributes one part to a common no-carry partition because product U=T.

Both base budgets are positive. The plus half has R>1. If the minus budget is zero, its 5-free half has H=r0, F=1/R. The integrated no_unary_uncharged_half theorem (UnaryArithmetic.lean) implies at least two leaves: with only one leaf the entire complete half forest would consist of a unary chain starting at the 5-free half, which would itself be an ordinary prime. For any pure leaf p=2^h-1, 1/(1-2^-h)<=F forces 2^-h<=x-x^2/2<x, hence h>m=(r0-1)/2. Two such leaves consume H>=2m+2>r0, contradiction. For each quotient pair the denominator-minus factor has R>1, hence at least one positive W. Therefore

    r0>=2Y+3 => R2(X)>=ell+2.                       (CHAIN)

This generalizes the earlier prime-power/coprime-block no-carry theorem to arbitrary nested odd divisors, including repeated primes, without requiring each ratio's ordinary forest to have a particular shape.

Let K=Omega(s) count prime factors with multiplicity, R=R2(X), H=2Y+1. If K>=R, form r0 by deleting the R-1 smallest prime factors (counting multiplicity) from s. The omitted factors can be restored one at a time, giving a chain of length ell=R-1. CHAIN forces r0<=H (r0 odd). The remaining K-R+1 factors are at least the deleted factors, so s<=r0^(K/(K-R+1))<=H^R. Thus

    Omega(s)>=R2(X) => a<=2(2Y+1)^R2(X).

In particular R2(X)=2 and s composite imply every proper divisor of s is <=2Y+1, and a<=2(2Y+1)^2. This statement allows q^m, m>=2, not just two distinct primes. X fixed gives an effective exponent cap on this subclass. It is not an unconditional bound on a.

### Optional strengthening for a pure quotient

If the denominator-plus quotient has W=0, F=(1+x+x^2/2)/(1+eta*chi(k)*y+y^2/2) lies between 1/(1-2x/3) and 1/(1-x) strictly. The lower bound follows from (1+x+x^2/2)(1-2x/3) - (1+y+y^2/2) >= x/3-x^2/6-5x^3/6-x^6/8>0 for x<=1/4. Pure leaves 2^h-1 have h>m and h odd (m>=3). Partition the forest into upward paths from distinct leaves by choosing one child at each internal vertex. Upward labels q>=2p-1 give product along the path <=(p+1)/(p-1)=1/(1-2^(1-h)) at its leaf; telescope using (q+1)/q<=(p/(p-1))*((q-1)/q). If there is no leaf with h=m+1, sum 2^(1-h) over h odd>=m+2 is <=2x/3, so F<=1/(1-2x/3), contradiction. Hence W=0 requires m even and (r+1)/2=m+1 prime (and its Mersenne number prime). Thus steps with r=3 mod4 or composite (r+1)/2 consume two positive budgets. This is an additional paper restriction, not used in the principal cap or finite exclusion.

## 3. Exact all-parity divisor certificates (M/C)

For each prime q<=149, q odd and q not in {3,5,11}, the code provides a contradiction to exact ordinary supply if q|s. Every source factor witness is checked by pow(2,2*q,p)=p-1 and trial-division primality; ordinary descendants are forced by divisibility of p+1. For q!=5, v5(2^(2*q)+1)=1 and the remaining ordinary root product is 1 mod3, with no 3 root. At most one ordinary prime in the entire forest can be 2 mod3 (each such prime supplies 3). Therefore the existence of one root p=2 mod3 in this subsource already contradicts the product parity, independent of e. This certifies all length-one BAD entries except q=5. q=19 uses 229 and 457 as source roots with 229|458. q=53,89,113,137,149 use an ordinary square in a forced p+1. q=83 uses 13063537 -> 6531769 -> 4057 -> 2029, with both 6531769 and 2029 supplying 7. These cover exactly 31 excluded q by exact integer checks. Some exclusions were previously known; this is a self-contained certificate for the needed finite range, not 31 claimed new infinite families.

For s divisible by any mixed pair among 3,5,11, corresponding source roots 13,41,2113 respectively supply 7 twice. For s divisible25, source roots 41,101 both supply3. For s divisible27, roots 13,279073 and descendant 139537 supply 7 twice (13 and139537). For s divisible121, source root 91961 has 9|91962. Thus if s has only prime divisors 3,5,11, then s in {1,3,5,9,11}. Complete binary forests at s=3,5,9,11 give X=1,2,3,4 respectively (s=1 has X=1). These are source-only controls, not asserted H2 solutions. Earlier X>=20 excludes all five values.

Consequently, for X=20 (Y=46,R2=2), composite s would satisfy all prime factors<=93 and hence only 3,5,11. Contradiction. The prime case below or equal149 is excluded as above. More generally R2(X)=2 and Y<=74 with H2 imply s is prime >=151, both e parities. This is a complete exclusion of the composite-s branch under these restrictions; no exhaustive scan of huge 2^(2s)+1 was needed.

## 4. Remove a fixed X assumption for an additional branch (M/C)

General elementary anchor: if R2(X)<=R0 and T>c>1, choose any positive w with norm(w)^R0<=c, norm(w)=5^w/2^l(w). Such w exists by irrationality of log2(5) and arbitrarily small positive fractional parts. If X>R0*w, the R0 copies of w plus the positive remainder give a no-carry partition of length R0+1, since f(X)>R0*f(w), f(n)={n log2 5}. Contradiction. Hence X<=R0*w. This is an effective bound on X independent of a or e; it needs an abundance lower anchor c>1 and bounded R2, not guaranteed for all H2.

If any of 3,5,11 divides s, the corresponding complete subsource is contained in D2. Exact ratios at these exponents are 16/13,64/41,1024000/838861. Thus T>c=1024000/838861. If R2(X)=2, use w=19; norm(19)^2<c, so X<=38. Exact floor-partition DP for x<=38 plus norm(x)>c gives max X=32, Y<=74. By Section 3 s must be prime >=151. Such s cannot be divisible by 3,5,11. Therefore

    H2, a=2s, R2(X)=2 => gcd(s,165)=1.

No fixed X assumption in this exclusion, both parities of e. The new result combines a direct bound and a closed complementary branch, but R2(X) can grow and X need not satisfy a fixed anchor. The large single-prime s case remains O.

## 5. Reproducibility and limitations

`python audit.py > verification.json`, repeated twice; `cmp` byte-identical. Actual output: 780 signed quotient controls, 380 pure-quotient leaf comparisons, 5150 integer spacing checks, independent DP floor-sum comparison for every X<=100, all 31 all-parity excluded q<=149, 6 repeated/mixed divisor certificates, complete four small binary forests. SymPy was used in exploration to find witnesses; all final certificate checks use Python standard library trial division and exact modular arithmetic, not probable-prime assumptions. The proof of the infinite chain theorem is paper mathematics, the finite controls test formulas and the explicit finite certificates. Lean/lake absent in this environment, no fresh kernel acceptance or axiom audit. Upstream official proof and original H2, R2 children, uniform X and a caps remain open. No assignment, lease, official submission, beat or note change. User's requested priority is absolute upper bound; we do not represent the conditional cap as the final solution.
