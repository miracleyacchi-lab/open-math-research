# Crystal components: three odd primes excluded, four odd primes finite

Date: 2026-12-17 JST. Status: partial paper proof of an infinite subfamily, using the accepted cubic/parabolic cross-exclusion for q=4,i=2, and exact six-row enumeration. Not a solution of the full conjecture, not Lean verified, not submitted. Original source: Abrate et al., The Biharmonic Mean, https://arxiv.org/abs/1601.03081. Main problem: https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique (checked open this turn). IMPORTANT PRIOR-ART CORRECTION: the upstream reduction https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.1601.03081.crystals_components_unique.R2.H2.R1.lean already explicitly establishes the necessary condition of at least THREE distinct odd primes in n+1. Its remaining H1 is open, and H2 is proved (https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R2.H2.R1.H2). The prime-power analysis below overlaps that earlier work, notably its cubic 88-divisibility argument. We give an alternative recurrence proof; the substantive strengthening here is exclusion of THREE distinct odd primes (necessity of FOUR), plus finiteness for four. No priority or exhaustive novelty audit claimed.

## 1. Setup and universal arithmetic

Use t_0=0,t_1=1,t_(i+1)(x)=(x-2)t_i(x)-t_(i-1)(x)+1, K_i(x)=2t_i(x)-1, P_i(x)=x*K_i(x)*(K_i(x)+1)-1. By established Vieta classification, any collision other than the isolated, unique crystal 35 has p>q>=4, j>i>=2, n=P_i(p)=P_j(q), k=K_i(p)<l=K_j(q), N=n+1=p*k*(k+1)=q*l*(l+1). Put D=gcd(k,l), u=k/D,v=l/D. All k,l,D,u,v are odd, gcd(u,v)=1 and v>u. The balance gives

 C=q*v^2-p*u^2=p*u*(v-u)/(Dv+1), so 0<C<p*u^2/k.

C is an integer. Since k>=2p-3>p, this implies u>=3 and k<p*u^2. Thus k does not divide l.

The difference recurrence gives strict growth in x>=4 and in positive index, and for p>=5, K_(i+1)(p)>2K_i(p) for i>=2. Explicitly
 K_2(p)=2p-3,
 K_3(p)=2(p-1)(p-2)-1,
 K_4(p)=2(p-1)^2*(p-3)+1.
In particular K_i(p)>p(i+1) for i>=3 (base i=3, then doubling induction), K_i(p)>p(i-1)^2 and K_i(p)>2p(p-1) for i>=4 (base i=4, then doubling induction). At i=5,
 K_5(p)>(p-3)K_4(p)>2(p-1)^2(p-3)^2>=128p^4/625>p^3,
where p-1>=4p/5 and p-3>=2p/5. This remains true for all i>=5. Direct induction at x=0 gives K_i(0)=i if i is odd and -(i+1) if i is even. Denote the positive odd integer |K_i(0)| by eta_i.

Lemma (D=1 excluded for i>=3). This recertifies the transport-matrix result by a shorter calculation. If D=1, set S=p(k+1), U=q(l+1), G=gcd(S,U), d=gcd(p,q), P=p/d,Q=q/d. Since kS=lU, S=Gl,U=Gk. Put G'=G/d, an integer. Then
 G'^2-PQ=PQ*(k+l+1)/(kl)>0.
The left side is an integer and k+l+1<2l, so k<2PQ<=2pq. This is impossible for i>=4 by the growth bound. For i=3 it forces q>=p-2. If q>=6, t_4(q)=(q-1)^2(q-3)+1>(q+2)(q+1), because the difference is q^2(q-6)+4q-4. Therefore q*t_4(q)>(q+2)t_3(q+2)>=p*t_3(p), and t_4(q)>t_3(p), giving P_j(q)>=P_4(q)>P_3(p). For q=4 or5 only (p,q)=(5,4),(6,4),(6,5),(7,5) remain. Their N values are respectively 2760,9360,9360,24780. At q=4 the increasing j=4,5,6,7 values are 1520,3480,6888,12320; at q=5 the j=4,5 values are 21450,154000. None equals the corresponding N. Hence D>1.

## 2. Larger cofactor is not a prime power

Theorem A. l has at least two distinct odd prime divisors.

Suppose l=s^b for an odd prime s. If D=1, the preceding lemma forces i=2. Then l divides p(k+1)=2p(p-1); because p and p-1 are coprime and l odd prime power, l divides p or p-1. This contradicts l>k=2p-3>=p.

If D>1 then D=s^a,v=s^(b-a), both nontrivial. Since v and u are coprime and s divides k, v is coprime to k+1. The balance p*u*(k+1)=q*v*(l+1) implies v|p. Also gcd(D,v)|K_i(0) by evaluating K_i(p)=k modulo the common divisor of D and p. Thus min(D,v)<=eta_i<=i+1, because D,v are powers of the SAME prime.

For i>=3, k=D*u<D*v<=D*p and k>p(i+1), hence D>i+1 and v<=i+1. If i=3 this is impossible since v is odd and exceeds u>=3. If i>=4 then u<=i-1 (u and v odd), giving k<p*u^2<=p(i-1)^2, contrary to section 1.

For i=2, if D>3 then v<=3, impossible. Thus D=3 and s=3. Since v|p and p>=6, any proper divisor v of p would yield k<3v<=3p/2<=2p-3=k. Hence v=p=3^c>=9 and l=3p. The balance forces 3p+1|(2p-3)(2p-2). Multiplying by 9 and reducing modulo 3p+1 yields 3p+1|88 (the two factors times 3 are congruent to -11,-8). This fails for p=9,27 and is impossible by size for p>=81. QED.

## 3. Consecutive Lehmer factors and exact power-of-two classification

For x>=4 let c=x-2, L_0=0,L_1=1,L_(r+1)=c L_r-L_(r-1), and T_(2r)=L_r, T_(2r+1)=L_r+L_(r+1). Then
 t_m(x)=T_m(x)*T_(m+1)(x), gcd(T_m,T_(m+1))=1.
Indeed L_(r+1)^2+L_r^2-c L_r L_(r+1)=1 is preserved by the recurrence. Substitution in both parities shows that the displayed product satisfies the t recurrence and initial values. Consecutive L values are coprime by Euclid, hence consecutive T values are coprime. Both T factors exceed 1 for m>=3. In particular t_m(x) has an odd prime divisor for m>=3.

Claim: for x>=5,m>=3, T_m(x) is a power of two precisely in the following cases:
 (i) x odd, m=3 and x-1 a power of two;
 (ii) x even, m=4 and x-2 a power of two;
 (iii) x=5,m=6.
For x=4 the exact values are T_(2r)=r,T_(2r+1)=2r+1.

Proof: put lambda=(c+sqrt(c^2-4))/2, C_r=lambda^r+lambda^(-r). The closed form for L gives L_(2r)=L_r*C_r and C_(2r)=C_r^2-2. The standard Lucas divisibility L_a|L_b for a|b follows from the closed form (the quotient is a symmetric integer polynomial in lambda^a,lambda^-a) or the Euclidean recurrence.

When x is even>=6, c is even, L_r is odd for odd r and even for even r. Odd-index T_m is odd>1. For even m=2r, r>=2, an odd r is impossible. Write r=2s. If s>=3 is odd, L_s is odd>1. If s>=2 is even, C_s=C_(s/2)^2-2 is 2 modulo 4 and >2, so has an odd prime. Thus only s=1, m=4, giving T_4=c.

When x is odd, the mod-2 period of L is 0,1,1, hence T_m is even exactly when 3|m. If m=3a is odd, a is odd, and
 T_m/T_3=1+sum_(b=1)^((a-1)/2) C_(3b).
This identity follows by grouping the geometric sum T_m=lambda^(-(m-1)/2)*(1+lambda+...+lambda^(m-1)) into length-3 blocks. Every C_(3b) is even (trace recurrence mod 2), and positive, so the quotient is odd and exceeds 1 if a>1. Thus only m=3 and T_3=x-1. If m is even, m=6s, L_(3s) contains L_3=(x-3)(x-1). The two factors are positive even integers differing by 2, and can both be powers of 2 only if they are 2 and 4, i.e. x=5. Here L_(3s)=L_3 * L_s^*, where L^* is a Lucas sequence with coefficient C_3=18 (identity from the closed form). For odd s>1, L_s^* is odd>1; for even s it contains L_2^*=18. Hence s=1 only. The q=4 values follow directly from L_r=r. QED.

Theorem A and this factorization already imply omega_odd(N)>=3, since l and t_j(q) are coprime and j>=3. This lower bound is already known upstream; no novelty claimed.

## 4. Excluding exactly three odd primes

Lemma (six-row classification). For any x>=5,m>=3 with K_m(x) having at least two distinct odd primes, if x*K_m(x)*(K_m(x)+1) has at most three distinct odd primes, then
 (x,m) in {(6,3),(9,3),(18,3),(10,4),(5,5),(5,6)}.
Proof: since t_m and K_m are coprime and t_m has an odd prime, t_m has EXACTLY one odd prime and K_m exactly two, and x supplies no additional odd prime. The two coprime T factors of t_m force one to be a power of 2. Section 3 restricts m to 3,4,5,6. For m=5,6, it forces x=5. For m=3, t_3(0)=2 and K_3(0)=3, so every odd prime of x must be 3 (specialize integer polynomials at 0 modulo that prime). If x is odd, x=2^a+1=3^b, a>=2; if x is even, x=2^a+2=2(2^(a-1)+1), a>=2, with 2^(a-1)+1=3^b. The only positive solutions of 2^c+1=3^b are (c,b)=(1,1),(3,2): for c>=2, b must be even mod 4, and (3^(b/2)-1)(3^(b/2)+1)=2^c forces factors 2,4. Thus x=9 if odd, x=6,18 if even. For m=4, x is even, x=2^a+2, a>=2. Since t_4(0)=-2,K_4(0)=-5, its odd part is a power of 5. The equation 2^(a-1)+1=5^b forces b=1: for odd b>1, (5^b-1)/4 is odd>1; for even b, 5^(b/2)-1 and +1 cannot both be powers of two (would force 5^(b/2)=3). Thus x=10. Exhausted.

The following is the complete finite check, with n=N-1. The rows are candidates from necessary conditions; the last row in fact has K_6(5)=463 prime and is excluded already by the lemma's hypothesis. It is checked anyway.
| (x,m) | n | factorization of n | unique crystal pair |
| (6,3) | 9359 | 7^2*191 | (49,191) |
| (9,3) | 111887 | 127*881 | (127,881) |
| (18,3) | 5317055 | 5*19*97*577 | (577,9215) |
| (10,4) | 12893599 | 17*593*1279 | (1279,10081) |
| (5,5) | 153999 | 3^2*71*241 | (241,639) |
| (5,6) | 1074159 | 3^2*41^2*71 | (639,1681) |
The attached verify.py exhausts every odd a in [3,isqrt(n)] with a|n, and tests (a+b)^2 divisible by (a+1)(b+1) for b=n/a. Exactly one pair in every row, with the stated parameter. This is the exact odd-crystal condition, not a weaker necessary sieve.

**Theorem B. Every collision has omega_odd(n+1)>=4.** If q>=5 apply Theorem A and the six-row lemma with x=q,m=j, then the exact check. If q=4 and i=2, the accepted cubic/parabolic intersection theorem in the upstream R3 reduction excludes this branch (R3.H2 proved; see https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.1601.03081.crystals_components_unique.R3.lean and the accepted integral point proof https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.1601.03081.crystals_components_unique.R3.H2.lean). If q=4,i>=3, D>1 and k cannot be a prime power: otherwise u=k/D is a nontrivial power of its sole odd prime, that prime divides l, and gcd(u,l+1)=gcd(u,v)=1. Balance forces u|q=4, impossible. Thus k has at least two odd primes, and the six-row lemma with x=p,m=i gives the same contradiction. This proves uniqueness for every n+1 with at most three distinct odd prime factors, with unrestricted magnitudes/exponents.

## 5. General valuation restrictions (not bounded prime support)

Let u0 be the full part of u supported on primes dividing D, and v0 the full part of v supported on primes dividing D. Write u1=u/u0,v1=v/v0. From the balance and coprimalities, u0|q, v0|p. In particular
 gcd(D,u)|eta_j, gcd(D,v)|eta_i, gcd(D,uv)|eta_i*eta_j.
This follows by specializing K_j(q) or K_i(p) at 0 modulo the indicated divisor, which divides the corresponding parameter. Thus an odd prime dividing both k and l with unequal valuations must divide eta_i if its exponent in l is larger, or eta_j if its exponent in k is larger; outside these index primes all common prime valuations agree. The excess common part is controlled in this sense but D itself is not bounded.

Since k<p*u^2 and v>u, we obtain u1>sqrt(k/p)/q and v1>sqrt(k/p)/p. Therefore for i>=5 both u1,v1 exceed 1 since k>p^3. In fact both exceed 1 for i=4 as well: if u1=1 then u|q and k<p*q^2<=p(p-1)^2, contradicting K_4(p)=2(p-1)^2(p-3)+1 for p>=6; for p=5 we have q=4 and u odd>=3 cannot divide q. If v1=1 then v|p and k<p^3; for p>=9, K_4(p)>p^3 (the ratio 2(1-1/p)^2(1-3/p) increases and exceeds 1 at p=9). For p=5..8 the only possible odd v>u>=3 dividing p are v=p=5 or7. But then u=3 or5 must divide K_4(5)=65 or K_4(7)=289, with u<v; no possibility. Consequently for i>=4, k and l have a shared odd prime (D>1) AND each has a prime absent from the other. This is an arbitrary-index/parameter theorem. It does not exclude a prime-rich collision.

## 6. Four-prime region is finite

Use the primitive divisor theorem of Bilu--Hanrot--Voutier, Existence of primitive divisors of Lucas and Lehmer numbers, J. Reine Angew. Math. 539 (2001), 75-122, DOI https://doi.org/10.1515/crll.2001.080 ; also stated with the exact Lehmer definitions in section 2, theorem 2 of https://link.springer.com/article/10.1007/s11139-021-00408-9 . For x>=5 take alpha=sqrt(lambda), beta=1/alpha; they are algebraic integers (roots of Z^4-(x-2)Z^2+1), (alpha+beta)^2=x and alpha*beta=1 are coprime nonzero integers, alpha/beta=lambda>1. Thus this is a Lehmer pair, and its odd/even Lehmer numbers are precisely T_m. Every T_m with m>30 has a primitive prime divisor, distinct across such indices. It is odd: for even x, 2 divides (alpha^2-beta^2)^2=x(x-4), and for odd x it divides T_3=x-1. Also T_a|T_b for a|b by the exact strong-divisibility result in ../2026-12-17-bilu-tichy-gcd/PROOF.md (or directly from the Lehmer formulas). Hence
 omega_odd(t_m(x)) >= number of divisors d>30 of either m or m+1.
For m>=61, m,m+1 and half the even member are three distinct such divisors. So t_m(x) has at least 3 distinct odd primes. In a collision with q>=5, l has >=2 distinct odd primes and is coprime to t_j(q). Thus j>=61 implies omega_odd(N)>=5. A collision with omega_odd(N)<=4 has j<=60. The earlier fixed-index finiteness theorem (Bilu--Tichy, with polynomial indecomposability and exclusion of standard pairs, ../2026-12-17-bilu-tichy-gcd/PROOF.md) gives finitely many integral (p,q) for each of these finitely many pairs. This use is not an effective explicit parameter cap for all pairs.

For q=4, the cubic i=2 branch is already excluded, and for i>=3 we proved that k cannot be a prime power. Applying the same Lehmer argument to x=p,m=i yields i<=60 when omega_odd(N)<=4. To finish finiteness with j variable, note q=4 implies n+2=P_i(p)+2 is a square. For fixed i>=2 the polynomial F(X)=P_i(X)+2=4X*t_i(X)^2-2X*t_i(X)+1 has degree 2i-1 and is separable. Here is a direct proof: in an algebraic closure of Q_2 let a root have 2-adic valuation -s. Necessarily s>0, since otherwise the constant 1 is a unit and the other terms divisible by 2. Monicity of t_i of degree i-1 gives the valuations of the three displayed summands as 2-(2i-1)s,1-is,0. The minimum must occur twice, and the only possibilities are s=1/i or s=1/(i-1) (the first-third equality at s=2/(2i-1) leaves a unique smaller middle term). If the two root groups, counted with multiplicity, have sizes A,B, then A+B=2i-1 and A/i+B/(i-1)=2 because the constant/leading coefficient ratio has valuation -2. Thus A=i,B=i-1. Each irreducible factor over Q_2 has roots of the same valuation (uniqueness of extension of the valuation); the valuation of its constant/leading coefficient ratio is integral, so its degree is a multiple of the corresponding denominator. Therefore each group is a single irreducible factor occurring once, and char 0 implies separability. The hyperelliptic equation Y^2=F(p) now has finitely many integral solutions by Siegel; an effective bound follows from Berczes--Evertse--Gyory, Effective results for hyper- and superelliptic equations over number fields, https://arxiv.org/abs/1301.7168, theorem 2.2 (degree >=3, nonzero discriminant). For each p,i there is at most one j since P_j(4) strictly increases. This covers every q=4 collision with at most four odd primes.

Consequently the set of all collisions with omega_odd(n+1)<=4 is finite, with NONE for <=3. No claim of effective absolute bound for q>=5 or absence of the remaining four-prime collisions. For unrestricted numbers of odd primes, no absolute index bound follows from BHV alone: e.g. consecutive integers may have very few large divisors.

## 7. Verification and remaining work

Actual local execution of verify.py on 2026-12-17: specialization=401; consecutive factorization=35343; exact power-of-two classification diagnostics=35937; growth inequalities=34928; four small D=1 cases and two cubic exceptions checked; all PASS (106615 total diagnostic cases). All six candidate rows have a unique crystal pair; the small support-inclusion cases also PASS. The diagnostics supplement proofs; the six-row enumeration is exhaustive in its proved finite set. No fabricated exhaustive search over the unrestricted conjecture. No Lean run, official submission, or comprehensive literature-deduplication audit. The original conjecture and R2.H2.R1.H1 remain open. Next: eliminate four-prime finite-index cases, then address arbitrary prime supports via the exact valuation/transport constraints. The present result excludes an infinite region by proof, not merely small n.
