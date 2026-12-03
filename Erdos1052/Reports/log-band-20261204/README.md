# Logarithmic-band budget for unrestricted exponent-prime sizes (2026-12-04)

Status M: deduction from the earlier squarefree-order and all-divisor theorems; C: exact arithmetic tests; O: original H2 remains open. Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

## Setting and previous inputs

Assume the exact balance

    (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p,

where a,e>0 and P is a finite set of distinct ordinary primes other than 2,5. Use the odd-e H2 branch, in particular e>1 and gcd(e,15)=1. The prime 3 is in the base five-source component. All other ordinary labels are 1 mod 6. The unique ordinary supply gives disjoint root packets C_d=Phi_(2d)(5) for d>1|e and disjoint child sets. Put J_p=(p+1)/[2^v2(p+1) 5^v5(p+1)]. For d>1|e, M_d=prod_{p|C_d} J_p and r_d is the number of p with J_p>1. Let N>1 divide e; K_N=prod_{d|N,d>1} M_d, R_N=sum_{d|N,d>1} r_d. Then K_N|M5, K_N>=7^R_N and K_N>=6^R_N R_N!. The prime labels used for different d are disjoint. We write ell(x)=floor(log2(x))+1 for a positive integer x.

The inherited squarefree-order theorem is:

    M_d=1 => min(P^-(d), ord_d(2), ord_d(5)) < A(1+ell(d)), A=2^44

for every squarefree d>1|e. This is M1(2) of `squarefree-order-budget-20261204/README.md`, from the explicit rational Matveev specialization and exact normalization. We use it as a previous mathematical theorem, not a newly verified formal theorem.

The inherited all-divisor inequalities use E=log2 N, n=ell(N), L=3+ell(K_N), U=A(1+n), tau=tau(N), u_q=max(v_q(2^(q-1)-1),v_q(5^(q-1)-1)), V=sum_{q|N} u_q log2 q. Put N0=prod_{q^k||N} q^min(k,u_q). They give

    E <= 2V+2log2(LU)+2 R_N log2(U)/tau,                    (A)
    log2(N/N0)/E <= 2 sqrt((log2(LU)+R_N log2(U)/tau)/E).  (B)

See `all-divisor-order-20261204/README.md`, M2 equations (3),(4). They hold for any N|e, with K_N and R_N rather than only their global bounds. The actual H2 does not imply the additional polynomial budget used below; it is a conditional class.

## M1. Uniform logarithmic-band theorem, with arbitrary child-product budget

Let y=P^+(N), E=log2 N, n=ell(N), m=ell(n), U=A(1+n). Choose an integer R0>=R_N and t>=1 with 2^t>4U and 2^(t-1)>R0. Such a t always exists. Divide all prime divisors of N into disjoint bands [2^D,2^(2D)), D=1,2,4,... . In a band set T_D=A(1+min(n,2tD)); v_D=floor(3T_D/D); let r count its primes above T_D. If r>=t, each t-element subset of those primes gives a different squarefree divisor d>1 of N, with P^-(d)>T_D and ell(d)<=min(n,2tD). By the inherited theorem, a packet with M_d=1 must have ord_d(beta)<T_D for beta=2 or 5, and so divides beta^i-1 for 1<=i<T_D. Each such integer is <2^(3T_D). Its distinct factors from this band number at most v_D, since every factor is >=2^D. Hence the number of leaf-only subsets is at most 2T_D binom(v_D,t). Every other packet needs at least one distinct internal root. The inequality

    binom(r,t) <= R_N + 2T_D binom(v_D,t)

also holds for r<t by the usual zero convention. If r>=2 max(v_D,t), binom(r,t)>=2^t and binom(v_D,t)<=2^-t binom(r,t), so R_N>binom(r,t)/2>=2^(t-1)>R0, impossible. Thus r<=2 max(v_D,t)-1.

For the remaining band primes q<=T_D, use the elementary Chebyshev bound theta_2(T)=sum_{p<=T} log2 p <4T for integer T>=2. Indeed the product of primes in (2^(i-1),2^i] divides binom(2^i,2^(i-1))<=2^(2^i); sum these bounds up to the next dyadic ceiling of T. This gives <4T (including endpoints). The count of small primes in the band is <=4T_D/D. Since T_D<=3AtD and v_D<=9At, the total count in each band is <30At and the total log2 weight of the band is <48AtD. If the last occupied band is indexed by D*=2^j then D*<=log2 y and the sum of its D and all earlier D is <2D*. The number of possible bands is at most m. Consequently

    omega(N) < 30At m,
    log2 rad(N) < 96At log2 y.                             (1)

These are new explicit bounds for any child-product budget for which the displayed t is chosen. They do not require a prior bound on y or the multiplicities. For K_N<=N^c, c positive integer, R_N<=cE<cn. Set t=50+m+ell(c+1), C_t=51+ell(c+1). Then t<=C_t m, 2^t>4U, 2^(t-1)>cn. Formula (1) proves

    omega(N)=O_c((ln ln N)^2),
    ln rad(N)=O_c(ln ln N * ln P^+(N)).                    (2)

For a fixed real polynomial exponent and fixed prefactor one can enlarge c to an integer for sufficiently large N. In particular these conclusions apply to N=e, K_N=M5. This extends the prior estimate of the number of prime factors <=ell(e)^B to all sizes. It is not an unconditional bound on e.

## M2. Largest-prime lower bounds and higher lifting valuations

If all multiplicities in N are at most H, then E<=H log2 rad(N). Formula (1) gives

    P^+(N)>N^(1/(96 A t H)).                               (3)

This includes H=1, squarefree N. Thus ln y=Omega_{c,H}(ln N/ln ln N) with K_N<=N^c.

For the lifting case suppose n>=2^45 and K_N<=N^c. The factorial bound gives log2 K_N>=R_N log2 R_N when R_N>=1, using ln(R!)>=R ln R-R+1. Since log2 U<=45+log2 n<=2 log2 n, split R_N>=sqrt n and R_N<sqrt n. In the former case R_N log2 U<=4 R_N log2 R_N<=4cE. In the latter R_N log2 U<=2 sqrt n log2 n<=2n<=4cE. R_N=0 is immediate. Write D0=log2 rad(N)>0. Because tau>=E/D0, (A),(B) imply

    E <= (2u_max+8c)D0+2log2(LU),                          (4)
    log2(N/N0) <= 2 sqrt(E[log2(LU)+4cD0]),                (5)
    log2(LU) <= 45+ell(c+3)+2m.

Here u_max=max_{q|N} u_q. Thus if u_max<=H, then

    ln y=Omega_{c,H}(ln N/ln ln N),

as in (3) (with changed constants). These deductions include bounded lifting valuations without bounded multiplicity.

More generally suppose y<=2^(n^theta), theta fixed in [0,1). By (1), D0=O_c(m n^theta)=o(n). Formula (4) gives

    u_max >= (E-2log2(LU))/(2D0)-4c = Omega_c(n^(1-theta)/log n)

along an unbounded such sequence. Formula (5) bounds the excess log weight beyond truncating at u_q by O_c(n^((1+theta)/2)*sqrt(m)). For every fixed H>=1 and lambda>=0 with theta+lambda<1, the log weight of prime powers q^k||N with u_q<=H n^lambda is at most

    H n^lambda D0 + log2(N/N0)
     = O_{c,H}(m n^(theta+lambda)+n^((1+theta)/2)*sqrt(m))
     = o(log N).                                          (6)

In particular, imposing u_max<=H n^lambda in this class is impossible along unbounded N. This strengthens the preceding polylog-prime-size concentration result to stretched-exponential prime-size bounds, and permits lifting valuations themselves to grow. It does not rule out large u_q without such a cap.

## M3. Computable finite-class exponent caps

Take rational theta=p/b, lambda=h/b, with b>=1, p,h>=0 and z=p+h<b. Assume y<=2^(n^theta), K_N<=N^c. There are two versions:

* Multiplicity version: max multiplicity<=H, h=0. Let C1=H, extra=0, jmin=1.
* Lifting version: u_max<=H n^lambda. Let C1=2H+8c, extra=94+2ell(c+3), jmin=45. Below n=2^45 the desired bound automatically includes all possibilities.

With C_t=51+ell(c+1), (1) or (4) gives, for j=floor(log2 n)>=jmin,

    n-1 < 96 A t C1 n^(z/b)+off,
    off=0 (multiplicity) or 2(45+ell(c+3)+2m) (lifting).

We used (2H n^lambda+8c)<=C1 n^lambda. Consequently, n^(1-z/b)<B m with B=2(96 A C_t C1+extra), since n>=2. Let j0 be the least integer >=max(jmin,ceil(2b/(b-z))) satisfying

    2^((b-z)j0) > B^b (j0+1)^b.                           (7)

It exists, and the ratio 2^((1-z/b)j)/(j+1) increases for j>=j0, since (1-z/b) ln 2>1/(j+1). Therefore n<2^j0 and N<2^(2^j0). To refine, test each whole dyadic interval 2^j<=n<2^(j+1), jmin<=j<j0. Then m=j+1 and t=50+m+ell(c+1). If v=2^j-1-off>0 and

    v^b > (96 A t C1)^b 2^(z m),                           (8)

that entire interval is excluded. Let j_refined be one more than the last nonexcluded j, initialized with jmin-1 for the small range. Then N<2^(2^j_refined). This is an actual explicit cap within each conditional class, not a finite scan of prime candidates. The endpoints are exact integer comparisons; no floating-point rounding is used. The j>=j0 part is excluded by the analytic inequality, not by enumerating an arbitrary number of intervals.

For c=2 and H=1, the refined exponents j are:

| theta | multiplicity (squarefree) | lifting with lambda=0 (u_q<=1) |
|---|---:|---:|
| 1/2 |117|126|
| 3/4 |239|256|
| 9/10 |609|652|
| 99/100 |6424|6850|

For example c=2, H=1, theta=1/2, lambda=1/4 in the growing-lifting version gives j=256. These numerical caps assume y<=2^(n^theta), not y<=n^theta. If N=e and the separate binary budget M2<=a^b2 is imposed, the previous two-source A2 bound yields a finite explicit cap on a as in the earlier all-divisor report. No such actual budget is proved here.

## C. Verification and limitations

`audit.py` tests the elementary prime-product inequality at 9999 integer thresholds, the small-order subset union on 48 groups of actual primes (5165 subsets, 3 small-order subsets), 2604 binomial inequalities, 56235 band-parameter comparisons, 1000 factorial inequalities, 114 cap cases, 206812 full dyadic interval comparisons and 2280 endpoint comparisons. `independent.py` recomputes all 9999 prime-product checks by trial division, all 5165 subset decisions by modular powers modulo the subset product, and all 114 caps, 206812 intervals and 2280 endpoints with independent exact integer comparisons. Synthetic groups are arithmetic tests, not H2 solutions. The first audit runs timed out in the large integer power comparisons. They were replaced by certified bitlength and Bernoulli bounds followed by exact integer comparison if required. No unfinished run is counted as passing. All mathematical arguments are stated independently of these finite checks. Lean/lake are not available in the execution environment, and no Lean verification or axiom audit of the new theorem was performed. There is no official submission or assignment change. Unrestricted M2 and M5, absolute bounds on a,e and H2 remain open.

Previous proofs and reference: [squarefree-order theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/squarefree-order-budget-20261204/README.md), [all-divisor theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/all-divisor-order-20261204/README.md), [Matveev specialization](https://doi.org/10.1016/j.jnt.2020.05.005). The earlier proof of the squarefree leaf-only criterion is the only transcendence input in the new band argument. We do not assert literature-wide novelty.
