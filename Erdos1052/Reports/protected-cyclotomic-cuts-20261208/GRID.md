# Protected two-axis grids for arbitrary fixed odd factorization patterns

2026-12-08 JST. Exact algebraic assembly and independent review note. The analytic input is the protected-factor cut law established separately by the root/polynomial agents. This note proves the complete grid assembly; it does not assert that every primitive factor with three or more odd prime divisors is protected.

## The protected input and actual setting

Write F_n(X)=X^n+1. For odd k>=3 put Q_k(Y)=F_k(Y)/F_1(Y). For coprime odd u,v>1 put

    D_(u,v)(Y) = F_(uv)(Y) F_1(Y)/(F_u(Y) F_v(Y)).

The input says that the source factors F_1(5^h), Q_k(5^h), and D_(u,v)(5^h), when supplied by an actual E forest, have the full all-scale low-prefix law: with fixed polynomial P of degree d and h->infinity,

    liminf log_5 S({p<=5^(z h)})/h >= min(z,d)

for every fixed z>0. The first two inputs are the previous `polynomial-cut-20261208/PROOF.md`; the third is the current protected generalized-binary result. The actual complete ordinary forests of distinct factors are disjoint by unique ordinary supply. This is the five-source orientation, retaining all literal H2 e parities.

## 1. General grid identity

Let K=UV be ANY fixed odd integer with gcd(U,V)=1, and choose chains

    1=U_0 | U_1 | ... | U_r=U,
    1=V_0 | V_1 | ... | V_s=V,

with proper steps u_i=U_i/U_(i-1)>=3 and v_j=V_j/V_(j-1)>=3. Either axis may be empty when its endpoint is 1. The numbers u_i can have many primes; the condition gcd(U,V)=1 guarantees gcd(u_i,v_j)=1 for every cell.

Define polynomial factors

    B_00(X)=F_1(X),
    B_i0(X)=F_(U_i)(X)/F_(U_(i-1))(X),
    B_0j(X)=F_(V_j)(X)/F_(V_(j-1))(X),
    B_ij(X)= F_(U_i V_j)(X) F_(U_(i-1)V_(j-1))(X)
             /[F_(U_i V_(j-1))(X) F_(U_(i-1)V_j)(X)]
                 (i>=1,j>=1).

Every factor is protected:

    B_i0=Q_(u_i)(X^(U_(i-1))),
    B_0j=Q_(v_j)(X^(V_(j-1))),
    B_ij=D_(u_i,v_j)(X^(U_(i-1)V_(j-1))).

In particular, polynomiality follows from the coprime two-generator factor and substitution. There is no use of coefficient alternation for three generators.

The protection is preserved under substitution: D_(u,v)(-1)=1, by canceling the simple zeros in its displayed quotient, so gcd(D_(u,v)(Y),Y+1)=1 for every integer Y. In an interior cell Y=5^(g U_(i-1)V_(j-1)), and Y+1 is also the product of the lower-left grid rectangle. Since Y=1 mod4 and Y>=5, Y+1 has v2=1 and an odd factor greater than1. Thus the protected-factor proof's obstruction to a truncation divisible by Y+1 remains applicable in every grid cell.

The product telescopes exactly:

    product_(i=0..r,j=0..s) B_ij(X)=F_(UV)(X)=X^K+1.      (G1)

Proof: the product of column j=0 is F_U. For each j>=1 the product over i>=1 is F_(UV_j) F_(V_(j-1))/(F_(UV_(j-1)) F_(V_j)); multiplying B_0j leaves F_(UV_j)/F_(UV_(j-1)). The remaining product over j telescopes to F_(UV).

Define increments A_0=C_0=1, A_i=U_i-U_(i-1) for i>=1, and C_j=V_j-V_(j-1) for j>=1.  Then

    degree B_ij=A_i C_j,
    sum_i A_i=U, sum_j C_j=V,
    sum_(i,j) degree B_ij=K.                              (G2)

## 2. All-scale law for arbitrary fixed K

Consider ANY sequence of actual E solutions with e=Kg->infinity. Set X=5^g and let D_ij be the full ordinary forest of B_ij(5^g). At a global label cutoff 5^(t e), each protected-factor law, with its fixed substitution exponent accounted for, gives

    liminf log_5 S(D_ij intersect {p<=5^(t e)})/e
      >= min(t, A_i C_j/K).

There are finitely many cells because K and the chosen chains are fixed. Their forests are disjoint, so smooth row charges multiply and logarithms add. Therefore

    liminf log_5 S(D5 intersect {p<=5^(t e)})/e
      >= G_(U,V)(t):=sum_(i=0..r,j=0..s) min(t,A_i C_j/K). (G3)

The total normalized charge is 1+o(1), giving the corresponding high-prefix upper bound 1-G_(U,V)(t). No restriction on root counts, depth, branching, X, or the number of distinct primes in the FIXED K is used. Thresholds may depend on K,t and the protected polynomials; (G3) is not uniform for arbitrarily moving K.

With a_i=A_i/U and b_j=C_j/V, the weight partition is the tensor product (a_i b_j). Its entries sum to one. Thus G_(U,V) is explicit, increasing and concave, and equals 1 once t reaches max_(i,j) a_i b_j.

## 3. Strict improvement over the corresponding quotient chain

First traverse all U steps, then all V steps. The earlier one-dimensional quotient-chain partition consists of

    a_i b_0 (0<=i<=r), and b_j (1<=j<=s).

The grid keeps the first group and splits each b_j into (a_i b_j)_(i=0..r). Hence

    G_(U,V)(t) - F_concat(t)
      = sum_(j>=1) [sum_i min(t,a_i b_j)-min(t,b_j)] >=0.   (G4)

If U,V>1, the inequality is strict for every

    0<t<max_(j>=1)b_j=(v_s-1)/v_s.

Indeed b_j>t and a nontrivial positive split imply sum_i min(t,a_i b_j)>t. The reverse concatenation is handled symmetrically.

For one step on each axis, u>=v, the grid degrees are (1,u-1,v-1,(u-1)(v-1))/uv. Compared to the better of the two orders of these fixed steps, u then v, only the outer weight c=(v-1)/v is split into a=(v-1)/(uv) and b=(u-1)(v-1)/(uv), a<=b. The improvement is exactly

    t              for 0<=t<=a,
    a              for a<=t<=b,
    a+b-t          for b<=t<=a+b,
    0              for t>=a+b.                            (G5)

## 4. Optimal axis chains and unrestricted prime count

For fixed U and V, splitting all composite steps into primes, and then ordering each axis's prime factors in nonincreasing order, maximizes G_(U,V)(t) simultaneously for all t.

Proof for one axis: splitting ab replaces (ab-1)c by (a-1)c and a(b-1)c, preserving total and increasing sum min. If adjacent a<=b are swapped, the pair proportional to (a-1,a(b-1)) becomes (b-1,b(a-1)); its smaller entry increases and larger entry decreases. Thus its min sum cannot decrease. Repeat swaps. Tensoring preserves domination because

    sum_(i,j)min(t,a_i b_j)=sum_j b_j sum_i min(t/b_j,a_i).

For any K with at least two distinct primes, split its ordered prime factors into a nonempty large-prime group U and a nonempty small-prime group V, with every power of a given prime kept on one axis. Then the concatenated optimized chains reproduce the optimal one-dimensional prime chain for K; (G4) gives a strictly stronger grid envelope in the indicated interval. Consequently this improvement works for arbitrary fixed odd K, with no bound of two on its distinct-prime count.

If K=p^a q^b has exactly two distinct primes, choose U=p^a,V=q^b and one prime per step. The grid is exactly the full primitive partition, since its cell degree is phi(p^i q^j) and its polynomial is Phi_(2p^i q^j)(X). For three or more distinct primes, the grid generally groups several primitive factors; no claim to the full totient envelope is made.

Example K=105, U=15 with U-steps (5,3), V=7: the grid degrees are (1,4,10,6,24,60), summing to105. The full primitive degrees are (1,2,4,6,8,12,24,48). The grid's larger60 cell is protected as D_(3,7)(X^5); it is not silently treated as a single three-prime cyclotomic factor.

## 5. Limits

The result is an all-size necessary mass-distribution theorem conditional only on actual E and a fixed divisor K of e. It gives no absolute e or a bound. It does not establish that e has a fixed nontrivial divisor along every escaping family. The K=1 case recovers the full-source law. Disjointness and analytic thresholds are not extrapolated from finite tests.
