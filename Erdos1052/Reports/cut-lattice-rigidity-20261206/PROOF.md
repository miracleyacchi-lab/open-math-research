# Low-residual cut lattice rigidity (2026-12-06)

Status M (mathematical proof), C (finite arithmetic regression), P (Lean helpers pending), O (original H2 open). Exact E and established unique ordinary-prime supplier forests D2,D5; no bounded-transfer or width assumption. This is a new arbitrary-cut argument, not a priority claim.

Fix beta=2 or 5, gamma=7-beta, n=a or e, D the source forest. For ancestor-closed A let H(A),W(A) be own and cross charge sums, F(A)=prod(p+1)/p, R(A) the root product of D minus A. Set c=v_gamma(beta^n+1), v(A)=n-H(A)>=1, M(A)=gamma^(c+W(A))*R(A), u(A)=M(A)-beta^v(A)>0. Exact telescoping gives beta^H(A) M(A)=(beta^n+1)F(A). In actual E, T=(1+beta^-n)F(D)=gamma^(c+W(D))/beta^(n-H(D)) in (1,2). Equal (v,u) gives equal F(A), hence equal A by the largest ordinary prime in the symmetric difference surviving in the ratio of the products. All nonempty five cuts have u=3 mod4.

## Exact determinant and uniform width

For incomparable A,B put C=A intersection B, U=A union B, P=A minus B, Q=B minus A, x=F(P)-1>0, y=F(Q)-1>0. The reduced denominators of x,y divide disjoint root products of D minus C: non-root denominator primes cancel against their unique parent in P or Q. Thus J=M(C)xy is a positive integer. Write m=M(C), t=beta^v(C), h=H(P), k=H(Q). Then beta^h u(A)=m(1+x)-t, beta^k u(B)=m(1+y)-t, beta^(h+k)u(U)=m(1+x)(1+y)-t, u(C)=m-t. Expansion gives

    u(A)u(B)-u(C)u(U)=beta^v(U) J.

In particular M(U)<=u(A)u(B). If both residuals <=K then all primes in D minus U are <=K^2, beta^v(U)<K^2, and gamma^(c+W(D))=T beta^(n-H(D))<2K^2. For binary this implies 5^X<2K^2; for five v(D)=X gives 5^X<K^2. No incomparable low cuts when the corresponding inequality fails.

Put x_A=u(A)/beta^v(A). Exact multiplicativity gives (1+x_A)(1+x_B)=(1+x_C)(1+x_U), hence x_U<x_A+x_B+x_A*x_B. The determinant implies x_U>1/K^2. If both beta^v(A), beta^v(B)>=3K^3, the right side is <=2/(3K^2)+1/(9K^4)<1/K^2, impossible. Thus early low cuts (u<=K, beta^v>=3K^3) form one chain for arbitrary n and transfer. Let V=max({0} union {v>=1: beta^v<3K^3}). Late low cuts number <=VK by injectivity (<=V ceil(K/2) binary). Width <=1+VK independent of n, labels and transfer. All residual-one cuts form a chain. Binary unit cuts reconstruct E at exponent v with same e,X,Y; original H2 preservation not automatic.

For five, H=H(D)=e-X, s0=ceil(log2(H+1))+2. Strict inclusion increases W by >=1. At most s0-1 early cuts have 1+W<s0; others have M divisible by 2^s0. Equal u implies equal 5^v mod 2^s0, hence equal v since ord_(2^s0)(5)=2^(s0-2)>H, and equal cuts. Nonempty u=3 mod4. Therefore the ENTIRE five cut family u<=K has cardinality <=ceil(log2(H+1))+2+(V+1)floor((K+1)/4). If 5^X>=K^2 the whole family is already a chain and bound improves to ceil(log2(H+1))+1+floor((K+1)/4). Fixed K gives O(log(e+1)), no path hypothesis.

## Multi-petal cut inequality

Let A_i=C union P_i, r>=2, nonempty pairwise disjoint P_i, U=union A_i. Set d=m-t, x_i=F(P_i)-1. Then m prod x_i is a positive integer by disjoint root denominators. Expand prod(d+m*x_i)-d^(r-1)[d+m(prod(1+x_i)-1)]. Its terms for subsets of size j>=2 have coefficients (m^j-m*d^(j-1))*d^(r-j), all positive. The full-set coefficient >=t*m^(r-1) by factoring the difference of powers. Rescale by beta^sum H(P_i) to obtain

    prod u(A_i) >= u(C)^(r-1)u(U)+beta^v(U) M(C)^(r-2).

In particular for r>=3 and all u(A_i)<=K, M(C)^(r-2)<K^r; three disjoint nonempty increments force all labels still outside C to be <K^3. No width/shape restriction.

## Simultaneous gcd bound

An adjacent cut A'=A union {p} satisfies beta^b u(A')=u(A)+M(A)/p, so gcd(u(A),u(A'))=1 since gcd(u(A),M(A))=1. If both exceed 1 they are multiplicatively independent.

More generally G divides beta^n+1 and beta^v_i+u_i for r independent positive integer u_i>=2 coprime to beta. K=max u_i. For integer B>=1 take (B+1)^r points sum h_i v_i mod n with 0<=h_i<=B. A circular gap <=n/(B+1)^r gives distinct coefficient vectors with signed differences h_i in [-B,B], not all zero, and d=sum h_i v_i-kn with |d|<=n/(B+1)^r. Mod G, beta^d=(-1)^(sum h_i-k) prod u_i^h_i. Clear negative powers: resulting integer N is nonzero, by distinct beta valuations when d!=0 and multiplicative independence otherwise. It satisfies 1<=G<=|N|<=2 beta^|d| K^(rB). Thus

    log_beta G <= log_beta 2 + n/(B+1)^r + r B log_beta K.

For r=2 take B=ceil((n/log_beta K)^(1/3)): log_beta G <=1+3(n(log_beta K)^2)^(1/3)+2 log_beta K. This improves fixed-K source-cofactor exponent from square root to cube root on adjacent nonunit low-residual cuts. Neither useful low-cut coverage nor a contradiction for arbitrary large residuals follows. Both general bounded/unbounded-X escapes remain open; no absolute a bound or percentage increase.

Audit tests exact small local forests and relaxed integer controls, not full H2 or proof by testing. Lean arithmetic helpers alone are not formalization of the forest proof. Local Lean/Lake absent. Exact target previously recorded; this run's lookup of Erdos1052/target_H2.txt returned 404, so exact H2 declaration not independently reacquired; necessary E unchanged. No official checker/submission/role/lease operation.
