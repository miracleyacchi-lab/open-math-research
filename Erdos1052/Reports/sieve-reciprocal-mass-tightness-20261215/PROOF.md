# Uniform abundance tails under bounded reciprocal mass (2026-12-15 JST)

Status M: paper proof with classical Selberg upper sieve. C: finite exact arithmetic regression only. No open official node closed, no Lean or official checker run. Starting main f646ba12f887ad2316bd3ca59df375e5f9a6bb05; concurrent cumulative-path-cutoff-20261215 reviewed, parent 87b92c972144dbbcc33ece0267375e94540b8074. This extends section 4 of frontier-gap-stable-components-20261215 (ebd1d32afd50fb4fbe82c711f79ee5103aba9b0e).

Let n be any even unitary perfect number, a=v2(n), R={odd primes q:v_q(n)>=2}, S=sum_{q in R}1/q. Put F=2/(1+2^(-a)), F_B=product(1+1/x) over odd prime-power components x<=B. For integer B>=4 and real M>=exp(2), theta=1/ln M, we prove

  0<=F-F_B <= 24 exp(3 exp(1) S) B^(-theta) + 128000 exp(4S)/ln M + 6/sqrt(B).  (T)

For B>=exp(exp(1)), choose ln M=ln B/ln ln B. This gives O_S(ln ln B/ln B), uniformly over all UPN with S bounded. Unlike the previous report, no uniform tightness of the repeated-base reciprocal sums is required. No bound on number, size or exponents of repeated primes, leaves, branching or depth.

## 1. Uniform two-linear-form sieve

For even m>=2 and real x>=2, the number of primes q in (x,2x] for which mq-1 is prime is <=1200 (m/phi(m))^2 x/(ln x)^2. Take z=x^(1/12). Sieve the distinct integers q(mq-1) for integral q in (x,2x] by primes p<=z not dividing m, hence odd. There are exactly two distinct forbidden residue classes for each such p; CRT gives rho(d)=2^omega(d), counts N rho(d)/d+R_d with |R_d|<=rho(d), N<=2x. Both primes in a counted pair exceed z. Use Selberg upper sieve (G. Oh, Applications of the Selberg Sieve, Thm 1.1, p.1, https://web.math.princeton.edu/~gyujino/Selbergsieve.pdf). Its denominator is

  J=sum_{d<=z,squarefree,(d,m)=1} prod_{p|d}2/(p-2).

The weights in that theorem satisfy |lambda_d|<=f(d)/f1(d)<=d, with f(d)=d/rho(d), f1(p)=(p-2)/2. Hence its error is <=(sum_{d<=z}d^2)^2<=z^6=sqrt(x), since |R_lcm(d,e)|<=lcm(d,e)<=de. The empty sieve for z<2 satisfies the same upper bound trivially.

Group sum_{k<=z,(k,m)=1} tau(k)/k by rad(k). For every odd prime p, sum_{j>=1}(j+1)/p^j=(2p-1)/(p-1)^2<=2/(p-2). Thus J dominates this sum, itself >=H_m(sqrt(z))^2, where H_m(t)=sum_{u<=t,(u,m)=1}1/u. Splitting integers into m-supported and coprime factors gives H_m(t)>=(phi(m)/m) sum_{u<=t}1/u >=(phi(m)/m) ln t. Hence J>=(phi(m)/m)^2 (ln z)^2/4. The main term is <=1152 (m/phi(m))^2 x/(ln x)^2; (ln x)^2/sqrt(x)<=16/exp(2)<3 absorbs the error. Constants are uniform, even for arbitrarily large m.

Dyadic shells and the integral test yield for real M>=2

  sum_{q>M prime,mq-1 prime} 1/q <= 4000 (m/phi(m))^2/ln M.  (P)

Indeed sum_{j>=0}(ln M+j ln 2)^(-2)<=1/(ln M)^2+1/(ln 2 ln M)<=2/(ln 2 ln M). No prime-pair infinitude assumption.

## 2. Tail of actual ordinary forests

The identity prod_{p^f||n}(p^f+1)=2n implies each exponent-one odd prime has one supplying factor with multiplicity one. Ordinary children of p are its ordinary prime divisors of p+1, strictly smaller. Assign every ordinary vertex to its least descendant leaf: disjoint upward paths satisfy p_next-1>=2(p-1). Each leaf ell has ell+1=2^h prod_{q in R}q^w, h>=1,w>=0. Distinct leaves have distinct labels. Whole-path reciprocal sum <=2/(ell-1)<=4/(ell+1); tail over labels > integer B <=2/B.

Large-base leaves: if ell+1 involves q in R with q>M, write ell+1=mq, m even supported on {2} union R (q may also divide m). Overcount by all such m and all primes q>M with mq-1 prime. By (P), sum 1/(ell+1) <=4000/(ln M) times sum_{m even,supported}(m/phi(m))^2/m. This sum equals 4 prod_{q in R}(1+q^2/(q-1)^3)<=4 exp(4S), since q^2/(q-1)^3<=4/q. Their whole paths contribute <=64000 exp(4S)/ln M.

Small-base leaves: interpolate min(2/B,4/(ell+1))<=4 B^(-theta)(ell+1)^(-1+theta). Sum over all even labels supported on 2 and q<=M in R. Euler product is (2^(1-theta)-1)^(-1) prod_{q in R,q<=M}(1-q^(-1+theta))^(-1). First factor <3, q^theta<=exp(1), q^(-1+theta)<=1/sqrt(3), and -ln(1-u)<=3u. Thus these paths contribute <=12 exp(3 exp(1) S) B^(-theta).

Repeated components >B contribute <=3/sqrt(B): bases <=sqrt(B) give <=sqrt(B) terms each <1/B; larger bases are bounded by integer inverse-square tail <=2/sqrt(B). Since F<2 and 1-prod(1+1/x)^(-1)<=sum 1/x, multiply reciprocal estimates by 2. This proves (T).

## 3. Consequences

Uniform boundedness of S alone suffices; in abstract families of finite prime sets it does not imply uniform tightness (divergence of the prime reciprocal sum). No such abstract set is claimed to be a UPN.

If a_j tends to infinity with S_j bounded, diagonalize membership of every fixed odd prime-power component and absent/ordinary/repeated status of every prime. Uniform tails imply the stable component product is exactly 2. As in frontier-gap-stable-components-20261215, the limiting ordinary forest has either infinitely many stable repeated components, infinitely many stable ordinary leaves, or at least two disjoint infinite ordinary components. The last claim invokes that report's paper-level single infinite prime-path irrationality argument; without it one still gets at least one infinite component if the other alternatives fail. If every fixed prime is eventually not repeated, stable leaves are Mersenne primes; when there are only finitely many, branch vertices are finite and infinite paths eventually have p_next=2^h p-1. Neither infinite Mersenne leaves nor multiple pure dyadic rays are excluded.

Unconditional quantitative obstruction to escaping abundance: for B>=exp(exp(1)), T gives F-F_B <= [24+128000 ln ln B] exp(3 exp(1) S)/ln B +6/sqrt(B). If F-F_B>=delta>0 and 6/sqrt(B)<=delta/2, then

 S >= [ln ln B-ln(24+128000 ln ln B)+ln(delta/2)]/(3 exp(1)).

Thus any positive fixed abundance mass escaping beyond B_j tending to infinity forces S_j at least (ln ln B_j-ln ln ln B_j-O_delta(1))/(3 exp(1)). Does not prove universal bounded S.

## 4. Scope

Original H2 and its exact R2 children, parity children and parent/8|e sibling viewed on Left to Solve 2026-12-15: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 . PR 169273 merged 2026-12-05 (reduction only). For original sole-five class S=1/5, prior sharper polynomial-logarithmic bound remains preferred. New estimate addresses ancestor R1.H2 and full problem, and applies to both e parities and sibling without their congruence assumptions. No absolute a,L,K upper bound; no formal verification, official checker, submission or merge. No exhaustive historical priority, PR or authenticated lease audit. Recent five-frontier-valuation and cumulative-path-cutoff reports are independent prior research, not reverified here. Sources: https://www.erdosproblems.com/1052 ; Graham, Unitary Perfect Numbers with Squarefree Odd Part (1989); Selberg upper sieve cited above, no GRH. See check.py for finite arithmetic regressions; independent local JS had identical output.
