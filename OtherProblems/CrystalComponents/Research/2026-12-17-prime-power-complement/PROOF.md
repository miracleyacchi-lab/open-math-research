# Prime-power complement bounds and elimination of the four-prime index-three branches

2026-12-17 JST. Status: unconditional paper lemmas and exact bounded-region enumeration, not a solution of the conjecture, not Lean verified. Original source: Abrate et al., https://arxiv.org/abs/1601.03081 . The parent https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique was checked and R3.H3 remains open. Prior inputs: ../2026-12-17-prime-support-four/PROOF.md (b8a1896c7359a9559b85b2aebb43543916907a0f), ../2026-12-17-four-prime-small-indices/PROOF.md (d7f9c3c7c1d41a303ffc09f6f8f14f35b1932667), and ../2026-12-17-reduced-quotient/PROOF.md. The prime-power bound in section 2 uses the same square-coordinate arithmetic as upstream reductions/Arxiv.1601.03081.crystals_components_unique.R2.H2.R1.lean, private theorem prime_power_le (https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.1601.03081.crystals_components_unique.R2.H2.R1.lean). The effective complement bound and consequences are developed below. No exhaustive novelty or priority claim.

## 1. Setup

Let t_0(x)=0,t_1(x)=1,t_(i+1)(x)=(x-2)t_i(x)-t_(i-1)(x)+1, K_i=2t_i-1, N_i=x*K_i*(K_i+1), P_i=N_i-1. By the established Vieta classification and monotonicity, a nontrivial collision has p>q>=4, j>i>=2, n+1=N=p*k*(k+1)=q*l*(l+1), k=K_i(p), l=K_j(q), l>k. The isolated 35 is unique. Put D=gcd(k,l), u=k/D, v=l/D. All are positive odd and u,v are coprime. The earlier elementary quotient identity C=q*v^2-p*u^2=p*u*(v-u)/(Dv+1) gives 0<C<p*u^2/k. Thus k<p*u^2 and u>=3 since k>=2p-3>p. Define eta_i=i for odd i, i+1 for even i. Direct recurrence at 0 gives t_(2r)(0)=-r,t_(2r+1)(0)=r+1, so gcd(p,k)|eta_i. Growth gives k>p(p-2) if i>=3 (first at i=3), and k>=t_i(p)>=(p-3)^(i-1). Both t_i and K_i are strictly increasing in integer x>=4 (for i>=2) and index. We use the previous packet's proof that l has at least two distinct odd primes, and that D>1 for i>=3. For q=4,i>=3 this also implies k has at least two odd primes, since otherwise u>1 is a power of the shared prime and would divide q=4 by balance. The cubic/parabolic i=2,q=4 intersection is already excluded by accepted R3.H2.

## 2. Uniform effective bound for bounded prime-power complement of l

Let l=s^a*m, where s is an odd prime, a>=1, gcd(s,m)=1. We show explicit bounds solely in m, uniformly in s,a,i,j,p,q.

If s does not divide k, then s^a|pRT, where R,T are the square-coordinate factors satisfying k=2RT-1 and R^2+pT^2=pRT+1. Here one can take R=L_r+L_(r+1), T=L_r for i=2r, or R=L_r+L_(r+1),T=L_(r+1) for i=2r+1, with L_0=0,L_1=1,L_(r+1)=(p-2)L_r-L_(r-1). The identity follows from L_r^2+L_(r+1)^2-(p-2)L_r L_(r+1)=1 and t_i=T_i*T_(i+1) in earlier packets. In particular R>T>=1 and R>=2. The identity R^2-1=pT(R-T) implies gcd(R,pT)=1 and R<pT (else R^2-pRT>=0 and pT^2>1). Because s is odd, either s^a|R or s^a|pT and then s^a divides one of R-1,R+1. Hence s^a<=R+1. Now 2RT-1=k<l<=m(R+1) implies T<=m (if T>=m+1 the opposite strict inequality holds). Consequently k<2p m^2. If i=2 specifically R=p-1,T=1, so l<=mp.

If s divides k, write b=v_s(k)>0. If a<=b, then v<=m. If a>b, s^(a-b)|p, because after cancellation in p*u*(k+1)=q*v*(l+1) this power is coprime to u*(k+1). Thus s^min(b,a-b)|gcd(p,k)|eta_i. Either s^(a-b)<=eta_i, giving v<=m*eta_i, or s^b<=eta_i, giving l=m*s^b*s^(a-b)<=m*eta_i*p. In the first alternatives k<p*u^2<p*m^2*eta_i^2, and in the last k<l<=p*m*eta_i<=p*m^2*eta_i^2. If i=2, eta_i=3, k=2p-3<2p and u>=3; when v<=3m this gives l=k*v/u<2mp, and otherwise l<=3mp.

Thus for all collisions,
 - i=2: l<=3mp;
 - i>=3: k<p*m^2*eta_i^2.
For i=2, N=p(2p-3)(2p-2)>2p^3 for p>=5. With C=3m, p>=l/C and l+1<2l imply l<C^3*q. For q>=6, l>=K_3(q)>=q^2, hence q<C^3; q=4,5 also satisfy this cap. Therefore l and p and j are effectively bounded. In fact p is recovered as floor(cuberoot(floor(N/4)))+1, since 4(p-1)^3<N<4p^3.
For i>=3, k>p(p-2) implies p<m^2*eta_i^2+2. Also (p-3)^(i-1)/p>=2^(i-1)/5, since p>=5; therefore 2^(i-1)<5*m^2*(i+1)^2. The ratio 2^(i-1)/(i+1)^2 increases for i>=3 and tends to infinity. Hence i is effectively bounded, then p,q,k,N and j are too (use t_j(q)>=j(j+1)/2). This proves effective finiteness with no restrictions on s or its exponent.

## 3. Smaller cofactor complement for the degenerate branch

Suppose q=4,i>=3, and k=s^a*m with s odd prime and gcd(s,m)=1. Then k<p*m^2 as well. Indeed if s divides l, no excess s-power can remain in u, since it would divide q=4; hence u<=m and k<p*u^2. Otherwise s^a|l+1=j(j+1) from balance and coprimality, so s^a<=j+1, since consecutive integers are coprime. Thus k<=m(j+1), while N=4*j*(j+1)*(j*(j+1)-1)>(j+1)^4 for j>=2 (write J=j+1>=3, J(J-1)>=(2/3)J^2 and J(J-1)-1>=(5/9)J^2). Since N<2p*k^2, it follows k^2<2p*m^4, hence k<p*m^2 for p>=5. This branch is therefore included in the sparse superset enumeration below, even when the prime-power complement of l is not small.

## 4. Complete exact enumeration for m<=50

The attached verify.py scans the entire superset supplied by section 2. Cubic branch: for q=4,...,(3M)^3-1 enumerate j>=3 until l>=(3M)^3*q, compute N and the unique possible p via the exact integer cube-root test. Sparse branch: enumerate i>=3 until the exponential bound fails, and p>=5 with p<M^2*eta_i^2+2, stopping when (p-3)^(i-1)>=p*M^2*eta_i^2 (ratio monotone). Retain k<p*M^2*eta_i^2. Enumerate q from 4 to p-1 until N_(i+1)(q)>N; require q|N and 1+4N/q a square yielding an odd l>k; only then check complement and the second recurrence. All stopping conditions are monotone. For section 3 the sparse superset includes all q=4,i>=3 collisions with complement of k<=M, regardless of l's complement. At M=50 there were zero balanced sparse candidates before testing either complement or recurrence. No arbitrary size, prime, exponent or index cutoff.

Actual local rerun on 2026-12-17: python verify.py --max-complement 50
M=50, first_failed_index=24, cubic_second_rows=1692659, cubic_balanced=0, cubic_hits=0, sparse_first_rows=11489, sparse_q_candidates=5120877, sparse_divisible=624067, sparse_balanced=0, sparse_hits=0, hits=[], PASS (5.885 seconds in this run).
Thus every collision has l/s^a>=51 for every full prime-power factor s^a of l. In q=4,i>=3, also k/s^a>=51 for every full prime-power factor of k. The finite run is a complete exclusion in these bounded-complement regions only.

## 5. Index three: complete four-prime exclusion

Write omega_o for number of distinct odd primes. From previous packets every collision has omega_o(N)>=4; if omega_o(N)=4 then q>=5 entails j<=4, while q=4 entails i<=4 and i>=3. In each case the nonparabolic row of index j or i respectively has a cofactor with at least two odd primes. We classify rows with x>=5, m=3, omega_o(K_3(x))>=2 and omega_o(N_3(x))<=4.

Here t_3=(x-1)(x-2), two coprime consecutive factors, at least one odd >1. K_3=2x^2-6x+3 and gcd(t_3,K_3)=1. An odd prime of x that appears in t_3*K_3 must divide 3, by specialization t_3(0)=2,K_3(0)=3. If 3|x, then v_3(K_3)=1 (the first two terms are divisible by 9). Thus whenever K_3 has exactly two odd primes and 3|x it is 3*s^a, excluded for the applicable cofactor by section 4.

If t_3 has two odd primes, K_3 has exactly two and x contributes no new odd primes. Either 3|x, just excluded, or x=2^h with h>=3. Then each of 2^h-1 and 2^(h-1)-1 is a prime power. For a>=2 the number 2^a-1 can be an odd prime power only if prime: an even power is impossible mod 4, and for an odd exponent b>1 in r^b+1=2^a, the factor (r^b+1)/(r+1) is odd>1. Primality further forces a prime a by elementary geometric factorization. Thus h and h-1 are both prime, forcing h=3, x=8.

If t_3 has exactly one odd prime, then:
* x odd: x-1=2^a and x-2=2^a-1 is a prime power, so a>=2 is prime by the preceding argument. For a=2, x=5; otherwise a odd and 3|x. When K_3 has two odd primes, section 4 excludes it. When it has three, x must contribute no new odd primes, so x=3^b and 2^a+1=3^b, forcing x=9.
* x even: x-2=2^a, x-1=2^a+1 a prime power, a>=2. If a odd, x-1 divisible by 3, hence 2^a+1=3^b, forcing x=10. If a even, 3|x; with K_3 having two primes use section 4, else its three primes force x's odd part to be a power of 3. Since x=2(2^(a-1)+1), this gives x=6 or 18.
The elementary equation 2^c+1=3^b has only (c,b)=(1,1),(3,2): c>=2 forces b even mod 4, then the factors 3^(b/2)-1 and +1 are powers of two differing by 2 and thus equal 2,4.
All finite rows (5,3),(6,3),(8,3),(9,3),(10,3),(18,3) have exactly one crystal factorization by the executed check_small.py. Therefore both (i,j)=(2,3) with q>=5 and q=4,i=3 are completely excluded when omega_o(N)<=4. This is not an exclusion of index three with unrestricted prime support.

## 6. Index four: further restrictions

Now t_4=(x-2)(x^2-3x+1), coprime factors, the second always odd>1; K_4=2x^3-10x^2+14x-5. Any odd prime of x appearing in their product t_4*K_4 divides 5, by specialization at 0. If x is odd, both t factors have odd primes; hence t_4 has exactly two odd primes, K_4 exactly two, and x=5^a. Then v_5(K_4)=1, because x=5 gives K_4=65 and if 25|x, K_4=-5 mod 25. Its prime-power complement is 5, excluded by section 4, on either the larger cofactor (j=4) or smaller one (q=4,i=4).

If 3|x then 3 is outside t_4*K_4, so t_4 has exactly one odd prime and K_4 exactly two. The first factor x-2 must be a power of two, x=2^a+2 with a>=2 even (since 3|x). As 2^(a-1)+1 is then not divisible by 5, x can have no odd prime other than 3. Thus x=6 or18 by the equation above. Both checked unique.

If x=2^h, h>=3, the two factors of t_4 must each have exactly one odd prime. The odd part 2^(h-1)-1 of x-2 is prime, so h-1 prime. Either h=3,x=8, checked unique, or h even>=4. In the latter case x=y^2 with y>=4, and x^2-3x+1=(y^2+y-1)(y^2-y-1), coprime odd integers >1 (their gcd divides 2y and is coprime to y). This gives a third odd prime in t_4, contradiction.

If t_4 has exactly one odd prime and K_4 has three, x contributes none and x=2^a+2, odd part 2^(a-1)+1=5^b. This equation forces b=1: for b>1 odd, (5^b-1)/4 is odd>1; for b even, 5^(b/2)-1 and +1 would both be powers of two differing by 2, impossible. Thus x=10, checked unique. All remaining index-four rows have K_4 with exactly two odd primes. If 5|x then 125|K_4, since otherwise the full 5-part is 5 or25 and the complement bound excludes it. If t_4 has two odd primes, x must have the form 2^h*5^b, h,b>=1 (the pure powers of two and odd case already excluded). The condition 125|K_4 rules out b>=2 because then v_5(K_4)=1. Thus x=5*2^h and 125|K_4 means 14*2^h=1 mod 25, i.e. 2^h=9 mod25. Since 2 has multiplicative order 20 modulo25 and 2^14=9, h=14 mod20. These necessary conditions need not be sufficient.

So the only remaining four-prime branches are (2,4) or (3,4) with q>=5, and (i=4,q=4,j>=5), and in every one the parameter x of the index-four row is even, not a multiple of three and not a power of two. K_4 has exactly two odd primes, and their full prime powers both exceed 50. If t_4 has two odd primes then x=5*2^(14+20b) for b>=0. No claim that any remaining branch is solvable or empty.

## 7. Checks and limitations

Actual local check_small.py rerun passed all 11 distinct rows: index 3 at 5,6,8,9,10,18, index 4 at 5,6,8,10,18. Exhaustive enumeration of every odd divisor a from 3 through isqrt(n) tests the exact crystal quotient, not just a necessary condition. All prior theorems cited are paper proofs except the noted upstream accepted reduction. Neither the unrestricted conjecture nor all four-prime cases are solved here. No Lean run, official submission or comprehensive literature audit. The main unrestricted obstruction remains when both cofactors have large complementary factors and the prime support itself is unrestricted.
