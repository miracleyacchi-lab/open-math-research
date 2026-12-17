# Two-sided prime-power complement bounds and complete smaller-cofactor exclusion through 9

Date: 2026-12-17 JST. Status: unconditional partial paper proof and executed finite exclusion for a rigorously bounded complement; NOT a proof of the full conjecture, not Lean verified, no official submission or exhaustive novelty audit. Original problem: Abrate et al., The Biharmonic mean, https://arxiv.org/abs/1601.03081 . The research-open formal statement was checked at https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB1601.03081%C2%BB/UniqueCrystalComponents/ and https://thsis.org/problems/arxiv-1601-03081-unique-crystal-components . The preceding packet ../2026-12-17-prime-power-complement/PROOF.md (627449ac2eb577091028a385fdb7ebe59724689e) proved effective finiteness for the larger cofactor's prime-power complement and the smaller one only when q=4. This packet treats the smaller cofactor with arbitrary q, gives one explicit polynomial bound valid on BOTH sides, and completely checks smaller complements through 9.

## 1. Exact setup and prior lemmas

Let t_0=0,t_1=1,t_(i+1)(x)=(x-2)t_i(x)-t_(i-1)(x)+1, K_i(x)=2t_i(x)-1, N_i(x)=x*K_i(x)*(K_i(x)+1), P_i=N_i-1. The established Vieta classification and monotonicity reduce a distinct collision (except the isolated, unique 35) to p>q>=4, j>i>=2, k=K_i(p)<l=K_j(q), N=n+1=p*k*(k+1)=q*l*(l+1). Put D=gcd(k,l), u=k/D,v=l/D. The integers k,l,D,u,v are positive odd, gcd(u,v)=1. Prior packet ../2026-12-17-reduced-quotient/PROOF.md proves
 C=q*v^2-p*u^2=p*u*(v-u)/(Dv+1), 0<C<p*u^2/k, u>=3, k<p*u^2, N<75*u^15.
For clarity, the last bound follows for i>=3 from k>p(p-2), hence p<u^2+2 and k<(u^2+2)u^2<5u^5. For i=2, 2p=Du+3. Put A=u^2-2C, B=A*D+3u. Then B*v=D*u^3+3*u^2+2C>0 and (u^3-A*v)*B=4C(u^2+C). Since k>=2p-3 and p>=5, C<5u^2/7. A is nonzero odd. For A<0, D<3u; for A>0, D<=B<=4C(u^2+C)<5u^4. Thus k<5u^5 in either case. Since p<3u^5, k+1<=5u^5, this yields N<75u^15. No bound on u itself is assumed.

For any index m>=2, eta_m=m if m odd and m+1 if m even. Specialization K_m(0)=m if m odd and -(m+1) if m even gives gcd(x,K_m(x))|eta_m. Growth gives K_i(p)>=2p-3>=7p/5 and K_i(p)>p(p-2) for i>=3. Also K_m(x)>=t_m(x)>=(x-3)^(m-1) for x>=4. All follow by the difference recurrence and the explicit K_2,K_3; in particular K_3(q)>=q^2 for q>=6. The square-coordinate form (Vieta descent, also proved in the preceding prime-power-complement packet) gives positive integers R>T with l=2RT-1 and R^2+qT^2=qRT+1, thus gcd(R,qT)=1, R^2-1=qT(R-T), R^2<qRT=q(l+1)/2.

## 2. Main theorem: arbitrary smaller cofactor complement

For EVERY collision, let k=s^a*m, s an odd prime, a>=1, gcd(s,m)=1. Then
                        N < 2*10^18*m^30.                 (A)
This is uniform in p,q,i,j,s,a and holds including q=4. Proof:

Case I: s does not divide l. Since s^a|q*l*(l+1) and gcd(s,l)=1, s^a|qRT. As R and qT are coprime and qT|R^2-1, the odd prime power s^a divides one of R,R-1,R+1. Thus R>=k/m-1>=2k/(3m). Also R^4<q^2(l+1)^2/4<qN/2<pq*k^2, since l+1<2l and k+1<2k. Consequently
                       16*k^2 < 81*m^4*p*q.                (B)
For i>=3, k>p(p-2) and (B) give p<9m^2/4+2<5m^2 and k<12m^4. Integrality yields k+1<=12m^4 and N<720m^10.
For i=2, k>=7p/5 and (B) give p<(2025/784)*m^4*q<3m^4*q, so N<4p^3<108*m^12*q^3. For q>=6, l>=K_3(q)>=q^2 and N>=q^5, hence q^2<108m^12, q<11m^6. The latter includes q=4,5. Thus p<33m^10 and N<143748m^30.

Cases II and III: let b=v_s(l)>0. If a<=b, then u<=m and N<75m^15. Otherwise h=s^(a-b)|q from the balance p*u*(k+1)=q*v*(l+1), since the s-part of u is coprime to v*(l+1). Hence s^min(b,a-b)|gcd(q,l)|eta_j. In particular q>=5. Either h<=j+1 or s^b<=j+1.

Case II: h<=j+1. Here u=h*m' with m' a divisor of m. Therefore N<75*(mh)^15. If h>=5, q>=h and j>=h-1 give N>=h*(h-3)^(2(h-2)). These imply h<12m: otherwise h>=12 and m<=h/12, so (h-3)^(2(h-2))/h^29 <75/12^15. The function on the left increases for real h>=12 (logarithmic derivative 2log(h-3)+2(h-2)/(h-3)-29/h>0). At h=12 it already exceeds the right side, since 12*9^20>75*12^15. The h=3 case automatically satisfies h<12m. Thus u<12m^2 and N<75*12^15*m^30=1155526618093977600*m^30<2*10^18*m^30.

Case III: s^b<=j+1. Since h|q, k=m*s^b*h<=m*(j+1)*q. From p<=(k+3)/2 and k>=7, N<k^3, thus
 N<m^3*(j+1)^3*q^3,
 (q-3)^(2(j-1))<m^3*(j+1)^3*q^2.
The left-side to q^2 ratio increases for q>=5, j>=3 (differentiate its logarithm), so 4^(j-1)<25*m^3*(j+1)^3. This forces j<9m: otherwise j>=9 and m<=j/9, and the sequence 4^(j-1)/(j^3*(j+1)^3) is increasing for integer j>=9, with ratio 4*(j/(j+2))^3>1; already at j=9 it exceeds 25/9^3. Now j+1<=9m. For q>=6, (q-3)^(2(j-1))>=(q/2)^4, hence q^2<16*(m*(j+1))^3<=11664*m^6 and q<108m^3. This includes q=5. Therefore N<729*108^3*m^15=918330048*m^15. All cases satisfy (A).

## 3. Explicit bound for the larger cofactor as well

For l=s^a*m with gcd(s,m)=1, the preceding prime-power-complement theorem gives l<=3mp if i=2, and k<p*m^2*eta_i^2 if i>=3. These are prior paper results; their assumptions are precisely the collision assumptions above. We derive a convenient unified polynomial bound. For i=2 that packet proves l<(3m)^3*q and q<(3m)^3, so p<l<(3m)^6 and N<4*3^18*m^18. For i>=3, the same packet gives 2^(i-1)<5*m^2*(i+1)^2. Thus i<12m: for i>=12m use m<=i/12 and the increasing sequence 2^(i-1)/(i^2*(i+1)^2) for i>=12, whose ratio is 2*(i/(i+2))^2>1; at i=12 it already exceeds 5/144. Then eta_i<=i+1<=12m, p<m^2*eta_i^2+2<146m^4 and k<21024m^8. Hence N<146*21024^2*m^20. Both bounds are smaller than 2*10^18*m^30 for m>=1.

Consequently for any collision and ANY full prime power s^a of E=k or E=l, we have E/s^a > (N/(2*10^18))^(1/30). The bound is independent of the number of primes. It does not imply a bound on N alone: the complement can grow.

## 4. Complete integer-only scan of the smaller complement m<=M

verify.py executes three necessary-condition supersets, checking exact recurrence equality. Case I i=2: enumerate q<=max(5,isqrt(108*M^12-1)) and j>=3 until N_j(q)>=108*M^12*q^3. The unique possible cubic p is icbrt(floor(N/4))+1 from 4(p-1)^3<N_2(p)<4p^3. Case I i>=3: enumerate 4(p-2)<9*M^2 and indices until 4*k>=9*M^2*p; then enumerate q with 16*k^2<81*M^4*p*q and N_(i+1)(q)<=N. Require q|N and 1+4N/q square yielding an odd l>k; test increasing recurrence to first crossing.

Case II (including a<=b): u<=M, or u=h*m' with h an odd prime power, m' odd<=M, gcd(h,m')=1. For h>=5 choose the first h0>=5 where h0*(h0-3)^(2(h0-2))>=75*(M*h0)^15. The ratio (h-3)^(2(h-2))/h^14 strictly increases for h>=5 (log derivative 2log(h-3)+2(h-2)/(h-3)-14/h>0), so h<h0. Include h=3. For the resulting finite set of u, use the prior exact reduced-u divisor algorithm, recertified in section 1: i=2 enumerate 1<=C<5u^2/7 and all divisors B of 4C(u^2+C), recover D and v from A=u^2-2C, D=(B-3u)/A, v=(u^3-4C(u^2+C)/B)/A. i>=3 enumerate p<u^2+2 and i until k>=pu^2; retain u|k and enumerate 1<=C<pu^2/k, recovering v=(pu^2+C)/(pu-CD). Both test oddness, coprimality, exact q=(pu^2+C)/v^2 and recurrence. This tests every necessary case.

Case III: enumerate j>=3 until 4^(j-1)>=25*M^3*(j+1)^3, then q>=5 until (q-3)^(2(j-1))>=M^3*(j+1)^3*q^2. For each i=2,...,j-1 use binary search in q<p<=(M*(j+1)*q+3)/2 to test N_i(p)=N_j(q). All break conditions monotone on the stated domains. No arbitrary cutoff on n, s, exponent, parameter, or index.

Actual local container executions:
M=5: Case I cubic rows 82349, sparse rows 31, q candidates 53, divisible 41; case II h_first_fail=16, u_max=65, u_values=14, cubic_divisors=805984, sparse_rows=7424, sparse_C_candidates=965, balanced=3; case III j_first_fail=13, second_rows=117, binary_checks=511. Collisions=0, 0.518 seconds.
M=9: Case I cubic rows 2768029, sparse rows 101, q candidates 319, divisible 212; case II h_first_fail=17, u_max=117, u_values=19, cubic_divisors=4004121, sparse_rows=28687, sparse_C_candidates=965, balanced=5; case III j_first_fail=14, second_rows=255, binary_checks=1422. Collisions=0, 10.95 seconds.
M=11 attempted, but the run timed out during case II. NO exclusion claimed for M=11.
All finite calculations are Python exact integer checks, not Lean-certified. In particular every collision has smaller complement >=11 (odd), so k cannot be a prime power, for arbitrary i,j,p,q. Together with the already established exclusion of prime-power l, both cofactors must have at least two distinct odd prime factors. This does not establish uniqueness for an arbitrary number of prime factors.

## 5. Exact unrestricted quadratic reformulation and remaining obstacle

With X=2k+1, Y=2l+1, the collision equations imply
 p X^2-q Y^2=p-q,
 4A^2=p(p-4)X^2+2p^2 X+p^2+4p+16,
 4B^2=q(q-4)Y^2+2q^2 Y+q^2+4q+16,
where A,B are the differences of the respective components. Conversely if p>q>=4 and odd integers 3<=k<l have N=p*k*(k+1)=q*l*(l+1) and both discriminants
 A^2=p^2(k+1)^2-4(N-1), B^2=q^2(l+1)^2-4(N-1)
are integer squares, then the pairs recovered from their sums p(k+1),q(l+1) and differences A,B are positive integer pairs with odd product N-1. Their components exceed 1, since a component 1 would make its sum N, but k,l>1. Both satisfy the exact quotient condition, and their unequal sums give distinct crystal decompositions. Hence the three quadratic conditions with the positivity and parity requirements are equivalent to a collision, not merely a relaxation. The recurrence classification is implicit in their integrality.

No contradiction has been established when both prime-power complements are unbounded. Neither the polynomial bound in (A), nor the quadratic reformulation supplies an absolute bound for all parameters; no full conjecture proof, Lean verification or submission is claimed.
