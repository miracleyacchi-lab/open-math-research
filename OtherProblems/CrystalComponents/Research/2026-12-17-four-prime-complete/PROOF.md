# Four odd primes excluded; arbitrary-index cross-transport bounds

Date: 2026-12-17 JST. Status: paper proof of uniqueness when the successor has at most FOUR distinct odd prime divisors, based on earlier ledger paper lemmas and the accepted cubic/parabolic exclusion. New unrestricted integer identities and growth bounds. NOT a proof of the full conjecture; no Lean verification, no official submission, no exhaustive novelty audit. Source: Abrate et al., The Biharmonic mean, https://arxiv.org/abs/1601.03081 . Parent checked this turn at https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique ; R3.H3 and original problem remain open. Prior packets: ../2026-12-17-prime-support-four/PROOF.md (b8a1896c7359a9559b85b2aebb43543916907a0f), ../2026-12-17-four-prime-small-indices/PROOF.md (d7f9c3c7c1d41a303ffc09f6f8f14f35b1932667), ../2026-12-17-prime-power-complement/PROOF.md (627449ac2eb577091028a385fdb7ebe59724689e). The present proof uses these earlier paper results; it does not represent them as formally certified. We reran the exact finite checks needed below independently with M=25.

## 1. Definitions and general identities

Let t_0(x)=0,t_1(x)=1,t_(m+1)(x)=(x-2)t_m(x)-t_(m-1)(x)+1; K_m(x)=2t_m(x)-1; N_m(x)=x*K_m(x)*(K_m(x)+1); P_m=N_m-1. Vieta classification and monotonicity reduce distinct crystal factorizations, except the isolated and unique 35, to p>q>=4, j>i>=2, k=K_i(p)<l=K_j(q), N=n+1=p*k*(k+1)=q*l*(l+1).
Define D=gcd(k,l), u=k/D, v=l/D, g=gcd(p,v), h=gcd(q,u). Then u,v are coprime positive odd, v>u. Since k=D*u,l=D*v, the balance reads p*u*(k+1)=q*v*(l+1).
Subtracting appropriate multiples gives the exact identities for C=q*v^2-p*u^2:
 C*(l+1)=p*u*(v-u),
 C*(k+1)=q*v*(v-u).
In particular C>0. Both g and h divide C, by its definition, and gcd(g,h)=1. Hence gh|C. Therefore
 l+1 | (p/g)*u*(v-u),
 k+1 | (q/h)*v*(v-u).
More strongly, with a=u/h,b=v/g and C0=C/(gh),
 C0*(l+1)=(p/g)*a*(v-u),
 C0*(k+1)=(q/h)*b*(v-u).
Also a|l+1 and b|k+1: since gcd(u,v)=1 and gcd(u,k+1)=gcd(v,l+1)=1, use the balance and divide out precisely the gcd of u with q and v with p. These identities hold for every possible collision with no restriction on prime support, including q=4 and i=2.

Since C>=gh and C=p*u*(v-u)/(l+1)<p*u^2/k, we obtain
 k*gh<p*u^2<q*v^2.
In particular
 k < p*q*a^2/g <= p*q*a^2,
 k < p*q*b^2/h <= p*q*b^2,
 k^2 < p*q*a^2*b^2.
Another independent refinement follows from l+1<= (p/g)*u*(v-u), hence k<(p/g)*u^2*(v-u)/v<=4*p*v^2/(27g), by maximizing x^2*(1-x) on 0<x<1. In particular b>sqrt(27*k/(4*p^2)), a>sqrt(k/(p*q)).

Theorem A. For i>=3 the prime supports of k,l are incomparable (each has an odd prime absent from the other). Indeed k>=K_3(p)=2(p-1)(p-2)-1>p(p-1)>=p*q for p>=5 (the difference K_3-p(p-1)=p^2-5p+3>0). Thus a>1,b>1. If all prime divisors of k divide l then each prime power in u divides q, by the balance and gcd(u,v)=1 (every prime of u is absent from k+1 and l+1); hence u|q, a=1, impossible. The reverse containment implies v|p, b=1. The earlier D=1 exclusion for i>=3 in the prime-support-four packet gives a shared prime too. This extends the earlier exclusive-prime assertion for i>=4 to i>=3, and supplies explicit lower bounds on the transfer parts for all indices.

Theorem B. Write A=min(a,b). In every collision with i>=3, p<25*A^7 and N<25^5*A^39. Proof: k<p*q*A^2. For i>=4, k>=K_4(p)=2(p-1)^2(p-3)+1>p^3/2 for p>=5, using p-1>=4p/5,p-3>=2p/5. Thus p<2*A^2. For i=3, N<4p^5. Since j>=4 and q>=4, t_j(q)>=t_4(q)=(q-1)^2(q-3)+1>=9*q^3/64, so N>=2*q*t_j(q)^2>=(81/2048)*q^7. Hence q<2*p^(5/7) since 8192/81<2^7. Now (4/5)*p^2<=p(p-1)<k<p*q*A^2<2*p^(12/7)*A^2, so p<(5/2)^(7/2)*A^7<25*A^7. In both cases k<p^2*A^2 and k+1<=p^2*A^2 by integrality, giving N<p^5*A^4<25^5*A^39. This is effective finiteness for a bounded A with i>=3, not absolute boundedness. It neither bounds A nor treats bounded A when i=2.

## 2. Prior reductions required for four-prime result

Let omega_o(z) count distinct odd primes dividing z. In a collision omega_o(N)>=4 by the prime-support-four packet, and the larger cofactor l has >=2 distinct odd primes. In q=4, the accepted cubic/parabolic cross result (R3.H2) excludes i=2; for i>=3, Theorem A and the prior D>1 lemma give >=2 distinct odd primes of k. The upstream reduction and accepted proof are https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.1601.03081.crystals_components_unique.R3.lean and https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.1601.03081.crystals_components_unique.R3.H2.lean .

The four-prime-small-indices packet proves: for x>=5, m>=5, omega_o(K_m(x))>=2, omega_o(N_m(x))<=4, the crystal P_m(x) has unique components. Its finite exceptional rows are independently checked here. Thus the nonparabolic row with larger index if q>=5, or the p-row if q=4, has index 3 or 4. The prime-power-complement packet excludes the index-three branches, and reduces the index-four row to:
 - x even, 3 not dividing x, x not a power of two;
 - K_4(x) has exactly two distinct odd primes;
 - t_4(x)=(x-2)*(x^2-3x+1), with coprime factors, has either one or two odd primes;
 - if it has two, x=5*2^h, h=14 mod 20;
 - if it has one, x=2^a+2, a odd>=3.
These reductions only use the bounded-complement exclusion for complements <=25 (rather than the earlier reported 50): odd x=5^e gives v_5(K_4)=1, and 5|x in a two-prime K_4 forces 125|K_4. For x=2^h*5^e with h,e>=1, e>=2 would give v_5(K_4)=1, so e=1 and K_4=0 mod 125 implies 14*2^h=1 mod25, hence h=14 mod20. The preceding packet's index-three classification uses complement 3. The new execution below checks the whole complement<=25 superset and all finite exceptional rows. Prior paper proofs for the reductions remain dependencies (not replaced by finite diagnostics).

## 3. Final index-four exclusion, elementary

First suppose t_4(x) has two distinct odd prime divisors. Then x=5*2^h, h=14 mod20. The odd integer (x-2)/2=5*2^(h-1)-1 is divisible by 3 since h is even. It is coprime to x^2-3x+1, an odd integer >1. Hence it must be a power of 3. But h>=14, so it is 7 mod 8, whereas powers of 3 are 1 or 3 mod 8. Contradiction.

Therefore x=2^a+2 with a odd>=3, so x=1 mod3 and N_4(x)=2 mod3, since K_4(x)=2x^3-10x^2+14x-5=1 mod3. In contrast N_2(p)=p(2p-3)(2p-2) is always 0 or 1 mod3; N_3(p)=p(2(p-1)(p-2)-1)*2(p-1)(p-2) is always 0 mod3. These residues exclude (i,j)=(2,4) and (3,4).

The last branch is N_4(x)=N_j(4). Since t_j(4)=j(j+1)/2, N_j(4)+1=(2j(j+1)-1)^2. At x=2^a+2 and a=1,3,5 mod6, respectively, the residues N_4(x)+1 mod9 are 0,3,6. The latter two are nonsquares, so a=1 mod6. Thus a=6c+1 with c>=1 and x=2(4^(3c)+1). Factor
 4^(3c)+1=(4^c+1)*(4^(2c)-4^c+1).
Both odd factors exceed 1, and their gcd divides 3 and is 1 because 4^c+1=2 mod3. In the remaining branch, omega_o(t_4)=1 and omega_o(K_4)=2; these supports are disjoint, so x can contribute at most one additional odd prime. By specializing t_4(0)=-2,K_4(0)=-5, any odd prime of x already in t_4*K_4 must be 5. The displayed factorization forces at least two odd primes in x. Thus 5 divides x and each of the two coprime factors of its odd part is a prime power. As 5|4^(3c)+1 implies c odd, 5|4^c+1, giving 4^c+1=5^e.
For odd e>1, (5^e-1)/4=1+5+...+5^(e-1) is odd>1, impossible for a power of two. For even e, the two positive even numbers 5^(e/2)-1 and 5^(e/2)+1 would both be powers of two differing by 2, hence equal 2 and 4; impossible. So e=1,c=1, x=130. But t_4(130)=2^7*11*19*79, contradicting omega_o(t_4)=1. This excludes the last branch.

Theorem C: Every collision has omega_o(n+1)>=5. Equivalently, all odd crystals n with at most four distinct odd prime divisors of n+1 have unique components. This proof uses earlier paper reductions with the explicit finite dependencies recertified below; no assumption on n's size, prime magnitudes or exponents. Not a proof of uniqueness for unrestricted prime support.

## 4. Exact computations executed in this turn

Local Python 3 run of verify.py --max-complement 25:
- Exhaustive divisor enumeration for 14 distinct finite rows (all unique): index 3 at 5,6,8,9,10,18; index 4 at 5,6,8,10,18; index 5 at 5; index 6 at 5,7.
- Exact factorizations t_8(6),t_8(18),t_5(9),t_6(9),t_4(130), and extra-prime tests for (5,11),(5,12); four small D=1 cases; congruences mod3,9,25: PASS.
- Complete bounded-complement superset for M=25: first_failed_index=22, cubic_rows=212790, sparse_rows=2939, sparse_q_candidates=473494, sparse_divisible=100447, no balanced candidates, no collisions. Completeness uses the prior bounds for the larger cofactor l=s^e*m and (only for q=4) the smaller one k=s^e*m: i=2 implies l< (3M)^3*q and q<(3M)^3; i>=3 implies k<p*M^2*eta_i^2, p<M^2*eta_i^2+2, 2^(i-1)<5*M^2*(i+1)^2. For q=4,i>=3, smaller complement<=M gives k<p*M^2. Thus all necessary cases are contained. For cubic candidates recover p=icbrt(floor(N/4))+1 from 4(p-1)^3<N_2(p)<4p^3. For the sparse case, use q|N and the discriminant 1+4N/q for an odd l>k. No arbitrary size cutoff. Every bound follows from the prior prime-power-complement paper lemma. None of the 14 finite-row checks or bounded-complement scan is a substitute for the infinite-branch proofs.
- 16264 synthetic balanced quotient diagnostics for the new transport identities and inequalities, PASS. These are not actual crystal collisions.
- Final execution time 1.382 seconds, ALL PASS.

## 5. Remaining gap

For i>=3 the cross-parts a,b>1 and A must grow along any infinite family of distinct collisions. Theorem C excludes all n+1 with at most four odd primes, but general prime-rich supports remain. No absolute bound on A, on k,l, or on p,q, and no exclusion of arbitrary i=2 prime-rich collisions. No Lean run, official submission, or exhaustive novelty audit.
