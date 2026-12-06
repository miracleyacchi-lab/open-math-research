# Independent audit: marked vertices, root-product bounds, and all large levels

2026-12-06 JST. Review of the proposed stronger root-product theorem. The source forest is the actual finite ordinary-prime forest arising from exact E. No source exponent is assumed bounded. All arithmetic arguments below are elementary; no external theorem, numerical regression, or Lean acceptance is used as a substitute for proof.

## Verdict and two quantifier clarifications

The proposed root-product inequality, the explicit marked-count bound, the high-density frontier characterization, and the simultaneous union bound over large prime-power levels are valid.

Two details must be explicit:

1. For a threshold M, take a representative prime power only for primes ell with ell^v_ell(t)>=M. Otherwise the first ell-power reaching M need not divide t.
2. The union bound counts distinct base cuts whose full-frontier cube has density greater than 3/8 at at least one eligible level. It does not count cut-level pairs, and it does not bound the number of individual cuts with a large g_A.

There is also a stronger zero-region consequence: such a high-density state is impossible at every modulus m>=Q^(1/3). This follows from distinctness of the marked frontier primes, as shown in Section 7.

## 1. Basic data and antichain product inequality

Write Q=beta^n+1, and let R_0 be the product of the actual ordinary source roots. Then Q=gamma^c_source R_0, so R_0<=Q. Every ordinary row has

    p+1=m_p product_children q,

where m_p is supported on 2 and 5 and m_p>=2. Therefore the product of the children is at most (p+1)/2<p. Iterating this inequality shows that the product of any antichain of proper descendants of p is at most p. The product of any antichain in the whole source forest is at most R_0.

For an ancestor cut A, its complement's roots form such an antichain. Their product R_A is at most R_0; it also decreases directly under each root replacement, by the factor (p+1)/(p m_p)<1.

## 2. Compression to marked vertices

Let m>=5 be odd and put F=(m-1)/2. Mark precisely the ordinary primes p satisfying m|2p+1. Thus every marked p is congruent to F modulo m and p>=F.

Let K be the number of marked vertices. In the forest obtained by connecting each marked vertex to its nearest marked ancestor, let c be the number of roots, U the number of unary vertices, L the number of leaves, and B the number of branching vertices. Then

    K=U+B+L,
    B<=L-c,
    K+c<=U+2L.                                      (1)

The compressed roots form an antichain in the ordinary forest.

## 3. Marked ancestor-descendant ratios

For a marked proper ancestor p of a marked vertex q, compose the actual row equations along their path. This gives

    p=Aq-B_0,
    A>=2,
    1<=B_0<=A-1.

In fact A is even, but the following estimate does not need that stronger fact. The intercept bound follows by composing maps x->a_i x-1 with a_i>=2.

The two marked congruences imply

    m | A+2B_0-1.

The expression is positive and at most 3A-3. Consequently

    A>=(m+3)/3=(2F+4)/3.

Using q>=F and B_0<=A-1,

    p/q >= A-(A-1)/F
        >= (2F+2-1/F)/3
         > (2F+1)/3
        >= sqrt(F).                                (2)

The strict step uses F>1. The last step is equivalent to

    (sqrt(F)-1)(2sqrt(F)-1)>=0.

Thus every compressed unary edge has ratio strictly greater than sqrt(F), uniformly for all odd m>=5, without small-modulus cases.

## 4. Root-product theorem

For a compressed branching vertex p, its compressed children are an ordinary descendant antichain, so their product is at most p. A compressed leaf has p>=F. Multiplicatively telescoping through the compressed forest therefore gives

    product_compressed_roots p
      >= F^(U/2+L)
      >= F^((K+c)/2).

The compressed-root product is at most R_0 by Section 1. Hence

    F^(K+c) <= R_0^2.                               (3)

Non-strict inequality is the correct general statement: one marked source root p=F can give equality. If no vertex is marked, K=c=0 and (3) remains valid, including an empty source forest with R_0=1.

For general odd m>=5, F^3>=m. Thus m>=Q^delta, delta>0, gives K+c<=6/delta.

For an actual cancellation modulus m|t, gcd(t,10)=1. Consequently odd m>=5 implies m>=7, and F^2>=m, because (m-1)^2>=4m for m>=7. In that case,

    m>=Q^delta  ==>  K+c<=4/delta.                   (4)

When K>0, c>=1, so K<4/delta. When K=0 that strict inequality is also immediate. This gives the safe real-valued exponent bound requested by the parent.

## 5. Density greater than 3/8 is equivalent to a saturated parity class

Fix a base ideal A whose full complement frontier contains r>=3 roots p_1,...,p_r. For a modulus m|t, m>=5, define its local density to be

    2^(-r) #{J subset [r] : m|g_(A union {p_i:i in J})}.

The cancellation support has no adjacent pair. In a three-cube, an independent set of four vertices is a parity class. The two-cut gcd identities on such a parity class imply m|2p+1 for all three changed roots.

If any frontier root is unmarked, choose it and two other roots. Every face in this fixed triple has at most three support vertices, so the full density is at most 3/8. Therefore density greater than 3/8 forces every frontier root to be marked.

One more step is needed to conclude that the density is exactly 1/2 for r>3. Since every frontier root is marked,

    p_i= -1/2 (mod m),
    (p_i+1)/p_i = -1 (mod m).

The divisions here are legitimate: m is odd and gcd(p_i,m)=1 follows from m|2p_i+1. The root product R_A and the smooth mass V_A are units modulo m. Each toggled m_p is a unit because m|t and gcd(t,10)=1. The exact cut identity gives

    m|g_(A union J)
      iff V_A=R_A (-1)^|J| (mod m).

Here m|g is equivalent to m|delta since m|t. Thus the support is either one whole parity class or empty. As m>2, the two parity classes cannot both occur. Nonzero density greater than 3/8 is therefore exactly 1/2.

Every such full frontier is a subset of the globally marked set. A frontier uniquely determines its complete complement, so the number of these base cuts is at most 2^K. This is a count of base ideals, not of individual supported vertices within all their overlapping cubes.

## 6. Simultaneous bound over every prime-power level above a threshold

Let M>=5 be any real threshold. Let P_M be the set of primes ell dividing t for which ell^v_ell(t)>=M. For ell in P_M define

    e_ell=min{e>=1 : ell^e>=M},
    m_ell=ell^e_ell.

By construction e_ell<=v_ell(t), and the m_ell have distinct prime bases. Hence

    product_(ell in P_M)m_ell | t,
    |P_M|<=log(t)/log(M).                            (5)

Every supported set at a higher level ell^j, j>=e_ell, is contained in the supported set at m_ell. If a full-frontier density is greater than 3/8 at the higher level, it is also greater than 3/8 at the representative level. Thus all eligible high-level base cuts are covered by the union of the representative-level exceptional families. There is no additional factor counting exponent levels.

From (3), the number K_ell of vertices marked modulo m_ell satisfies

    K_ell <= floor(2 log(R_0)/log((M-1)/2)).

Ignoring the extra compressed-root term c only weakens the bound. Consequently the number of distinct base cuts having density greater than 3/8 at at least one prime-power divisor of t of size at least M is at most

    [log(t)/log(M)]
      2^floor(2 log(R_0)/log((M-1)/2)).               (6)

This remains harmless when R_0=1 or P_M is empty; the actual exceptional family is empty in those cases. For t=1, log(t)=0 and there are no eligible prime powers.

For delta>0 take M=max(5,Q^delta). In the exact source setting,

    t=gamma^k-beta^d < beta^d <= beta^n < Q,

because the source ratio lies between 1 and 2 and d<=n. Therefore (5) gives |P_M|<1/delta. Each representative is a cancellation modulus, so (4) gives K_ell<4/delta. A safe simultaneous bound is

    # exceptional base cuts < delta^(-1) 2^(4/delta). (7)

The empty representative set is treated separately, with count zero, which still satisfies (7). For delta>=1 there are no eligible levels because M>=Q>t.

## 7. Stronger zero region from distinct frontier primes

The root-product argument gives more than a uniform count for sufficiently large moduli. If a high-density full frontier has r>=3 roots, they are distinct and all congruent to F=(m-1)/2 modulo m. In increasing order,

    p_i >= F+(i-1)m.

More exactly, the first three frontier primes have product at least

    F(F+m)(F+2m)=((m-1)(3m-1)(5m-1))/8 > m^3.

For example the difference from m^3 is

    [7(m-5)^3+82(m-5)^2+304(m-5)+344]/8 > 0

for m>=5. Alternatively F>=2m/5 gives the simpler lower bound

    (2m/5)(7m/5)(12m/5)=168m^3/125>m^3.

Each further frontier prime is at least m. Since their full product is R_A<=R_0,

    R_0 >= R_A=product_i p_i > m^r,

and therefore

    m < R_0^(1/r) <= R_0^(1/3).                    (8)

Thus there is no density-greater-than-3/8 full-frontier base cut at any cancellation modulus m>=R_0^(1/3). In particular, as R_0<=Q, there are none at any level m>=Q^(1/3). This improves the zero case in Section 6 from delta>=1 to delta>=1/3, with no sufficiently-large-n qualification.

The strict threshold is justified by 168/125>1. This conclusion excludes a local high-density state, not the source forest or the unitary perfect number itself: densities at most 3/8 and frontiers of width one or two remain possible.

## 8. Prime-power levels of the common square-face obstruction

The proposed additional quarter-density consequence is valid, with the prime-power restriction essential to the argument.

Let a full frontier have r>=2 distinct ordinary prime roots p_1,...,p_r and define

    E_ij=lcm(|p_i-p_j|,p_i+p_j+1),
    c_Q=gcd(t,gcd_(i<j)E_ij).

Suppose m=ell^j>=5 is a prime-power divisor of c_Q. Since m|t and gcd(t,10)=1, actually m>=7. Fix p_1. For every i, prime-power divisibility of lcm(|p_i-p_1|,p_i+p_1+1) implies divisibility of at least one of its two arguments. Thus

    p_i=p_1 or -p_1-1 (mod m).

There are at most two frontier labels smaller than m, one in each residue class. If there are two, their sum is m-1 and both are at least 3. Their product is therefore at least

    3(m-4)>m,

where the strict inequality uses m>=7. Every remaining label is at least m. Consequently:

* With no labels below m, the root product is at least m^r>m^(r-1).
* With one such label, the product is at least 3m^(r-1)>m^(r-1).
* With two, their product is greater than m and the remaining r-2 factors are at least m, again giving a product greater than m^(r-1).

Hence

    m^(r-1)<R_A<=R_0<=Q.                           (9)

In particular, if m=ell^j|t and m>=Q^(1/(r-1)), then m cannot divide c_Q. Some coordinate pair i,j has m not dividing E_ij. Every square in those two coordinates has at most one supported vertex: adjacent supported vertices are impossible, and two opposite supported vertices would force m to divide the corresponding reduced difference and hence E_ij. Partitioning the frontier cube into these squares gives density at most 1/4.

For all full frontiers of width r>=3 at once, the condition

    m>=max(5,sqrt(Q)),   m=ell^j|t

therefore implies cancellation density <=1/4. The inequality is non-strict at the density threshold, and the modulus threshold may include equality because (9) is strict.

This bounds each prime-power level of c_Q. It must not be stated as the same size bound for the entire potentially composite integer c_Q: divisibility of an lcm by a composite modulus can be distributed between its two arguments, and the two-residue-class conclusion would then fail.

## 9. Remaining scope limitations

These are actual arithmetic upper bounds on marked complexity and on the number of high-density full-frontier base cuts. They assume neither bounded branching nor concentration of smooth mass.

They do not bound all cancellation factors, all base cuts, all heights, or either source exponent. The Boolean families attached to different base cuts can overlap heavily. The union bound above avoids treating these families as disjoint, but it does not convert their local density restrictions into an absolute global exponent bound. No claim of completion of H2 or Erdős #1052 follows from this review.
