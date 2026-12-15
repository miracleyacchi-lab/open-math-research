# Disjoint cyclotomic packet budget for arbitrary odd-part factorization
2026-12-15 JST. Paper-level all-size continuation of projected marked carries and multiscale parent loss in exact odd-a H2. New prime-power-by-divisor lattice inequality; explicit consequence of prior chain bounds with unrestricted charged width. No absolute X bound or H2 closure, no Lean certification.

## 1. Setting
In actual single-five odd-a H2, n=2^a 5^e prod ordinary p, distinct ordinary primes outside 2,5; e=4 mod8, e>=41. Write u=e/4 odd >1. Five-source forest has total dyadic height Y=floor(X log_2 5), where X is binary-side five-charge. Fixed source root 313 owns 157,79 and has height 6. The ordinary prime roots of the integer factors Phi_(2d)(5^4), d|u, give pairwise disjoint complete forests by unique multiplicity-one ordinary supply. The base d=1 accounts exactly for 2*313, hence for all packets d>1 sum their heights =Y-6. Each nonbase packet is odd, 5-free, >1, and has H>=1. Rows p+1=2^h5^w prod ordinary children, h>=1,w>=0.

For a complete forest of ordinary root product Q, use P(z) = product of recursive row polynomials 2^h z^w prod child polynomials -1. Then P(5)=Q and P(z)=1 mod2 (all root polynomials reduce to -1=1 mod2). With H=sum h, K=#positive w <=H,
 ||P||_1<=3^H, support(P)<=2^K<=2^H.                (1)
Norm follows from ||row||<= (2^h+1) prod ||child|| <=3^h prod ||child||, since actual child labels are positive at z=5. Expansion selects only subsets of K positive marks; w=0 rows affect coefficients only.

## 2. Protected high carry interval (general polynomial identity)
Let A,B integer polynomials, U=A P-B, U(5)=0; C=U/(z-5) integer polynomial. Suppose A-B modulo 2 has degree D and all coefficients in degrees D-L+1,...,D-1 are zero, leading coefficient one (0<L<=D). Then C modulo2 has coefficient 1 at all positions D-L,...,D-1, by descending recurrence for multiplication by z+1. This uses P=1 mod2 and remains true if deg U>D. These L carries are odd nonzero integers. Split these positions into runs at internal nonzero coefficients of U. If s runs (s<=1+support U), within each run of ell positions successive absolute carries have ratio 5 in reverse order. Therefore sum(5^ell-1)<=4||C||<=||U|| by reverse triangle. AM-GM gives
 L <= s log_5(1+||U||/s).                         (2)
In particular the bound needs only a protected high interval, not a statement about all coefficient parities.

## 3. Prime-power lattice theorem (new)
Fix ANY odd prime q^alpha||u, v=u/q^alpha. For EACH j=1,...,alpha and r|v, take the distinct primitive packet d=q^j r, with height H_(j,r). Let f=phi(r)>=1, t=f+1. The cyclotomic identity
 Phi_(2q^j r)(Z) Phi_(2r)(Z^(q^(j-1))) = Phi_(2r)(Z^(q^j))
holds because q is odd and q does not divide r (direct root-order characterization). For the packet polynomial P, put A(z)=Phi_(2r)(z^(4q^(j-1))), B(z)=Phi_(2r)(z^(4q^j)). At z=5, U=A P-B vanishes.

B is monic of degree D=4q^j f. Its next possible nonzero coefficient is <=D-4q^j; deg A=4q^(j-1)f. Consequently A-B mod2 has a top gap of length at least L=4(q-1)q^(j-1). (The coefficient at D is one, independently of any cancellation at lower degrees.) Thus (2) applies. Norms and support of A and B are bounded by 2^f and t, respectively, because a cyclotomic polynomial is a product of f monic linear factors with unit-modulus complex roots. In particular
 ||U||<=2^f(3^H+1)<=2^(f+2H+1),
 s<=t(2^H+1)+1<=3t 2^H.
As log_5 2<1/2, log_5(1+||U||)<=H+f+1. Since L>=8q^j/3 for q>=3, (2) yields
 q^j <= 2 (phi(r)+1) 2^H (H+phi(r)+1).              (3)
The constant 2 is rounded upward. This applies separately to EVERY cell (j,r), not merely a quotient containing several primitive packets. In particular large q forces expenditure in every such disjoint packet, even if all other packet complexities and root sizes are unconstrained.

Let T=tau(v), N=alpha T, S=Y-6, sigma(v)=sum_{r|v} r. Sum logarithms of (3); use sum H<=S, phi(r)+1<=2r, sum_{r|v} log_2 r=(T/2)log_2 v, concavity log and phi(r)<=r. Then
 S >= N [ (alpha+1)/2 log_2 q -2 - (1/2)log_2 v
           -log_2(S/N+1+sigma(v)/T) ].              (4)
Equivalently the following explicit exponent cap holds for EVERY chosen maximal prime power:
 log_2 e <= 2+log_2 v + 2S/((alpha+1)T)
    + (2alpha/(alpha+1)) [2+(1/2)log_2 v+log_2(S/N+1+sigma(v)/T)]. (5)
This also gives a lower bound on X through Y=floor(X log_2 5), but does not cap X absolutely. For a sequence with Y->infinity and log_2 v=o(Y), the error beyond 2S/((alpha+1)T) is o(Y) uniformly because S<=Y, sigma(v)/T<=v. Therefore if log_2 e>=delta Y for fixed delta>0, necessarily
 (alpha+1)tau(v) <= 2/delta+o(1).
For fixed v and alpha=1 the asymptotic rate is <=1/tau(v). Example v=15 gives tau(v)=4 and rate <=1/4 (although 3,5 may already be excluded by prior arithmetic filters; a formally applicable example is any two allowed distinct fixed index primes). This exhibits the improvement from a whole chain to all disjoint lattice cells.

## 4. Unrestricted sorted prime-factor chain consequence
Write u=q_1...q_k (multiplicity), q_1>=...>=q_k odd primes; M_0=4, M_i=4 prod_{l<=i} q_l, M_k=e. The factors (5^M_i+1)/(5^M_(i-1)+1) are pairwise coprime by ordinary squarefreeness and divide 5^e+1; all are odd and avoid the base forest. Heights H_i sum exactly S. Let A=1+z^m, B=1+z^M for m=M_(i-1), M=M_i. The corresponding polynomial P gives U=A P-B vanishing at 5. Mod2 U=z^m+z^M, so (2) applies with L=M-m. Using (1), s<=2*2^H+3<=4*2^H (H>=1), ||U||<=2*3^H+2 and log_5(1+||U||)<=H+2. Since M-m>=2M/3,
 M<=6*2^H(H+2).                                   (6)
This is a direct unrestricted-height consequence of the earlier quotient carry method; the new point here is the explicit simultaneous factorization conclusion. Summing logs and using concavity,
 S >= 2k+sum_{i=1}^k (k-i+1)log_2 q_i
          -k log_2(6(2+S/k)).
The decreasing sequences (k-i+1) and log q_i have average-product >=product of averages (expand all pairwise differences), so
 S >= 2k+(k+1)/2 log_2(e/4)-k log_2(6(2+S/k)).
In particular
 log_2(e/4) <= 2S/(k+1)+2 log_2(6(Y+2)).           (7)
Here k=Omega(e/4). For any fixed delta>0, log_2 e>=delta Y along Y->infinity forces k<=2/delta-1+o(1). In particular if log_2 e /Y->1, eventually k=1 and e=4q with q odd prime, since k>=2 would imply limsup log_2 e/Y<=2/3 on that subsequence. More generally all k>=2 solutions satisfy e<=4*36*(Y+2)^2*2^(2(Y-6)/3). Prior multiscale bound e<=73728*2^Y/log_2 Y is independent and retained.

## 5. Limits, checks and sources
The lattice inequality constrains both the largest prime-power component and its complementary odd-part divisor count; the sorted chain covers arbitrary factorization. This excludes composite u in the near-maximal logarithmic growth regime even if e/2^Y tends to 0. But u prime, and subexponential e(X), are not ruled out. No unconditional bound on X or a, no new actual UPN, Lean proof or submission.

Previous quotient carries: https://github.com/miracleyacchi-lab/open-math-research/tree/b9173bc4126155df97d209e7a6ab4d565941b3e7/Erdos1052/Reports/projected-marked-carry-20261215
Previous multiscale parent loss: https://github.com/miracleyacchi-lab/open-math-research/tree/b1232360d64048aea8046c70d57c418829a28dae/Erdos1052/Reports/multiscale-parent-loss-20261215
Exact source factorization and e=4 mod8: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
