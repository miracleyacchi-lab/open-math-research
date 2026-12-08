# Independent review: coprime odd mixed source factors

2026-12-08 JST. Reviewer: global_source_structure. Verdict: **PASS for the proposed mathematical implication**, conditional on the previously stated fixed-polynomial deficient-cut theorem. This is not a Lean/kernel check or a proof of literal H2.

## 1. Polynomial identity and coefficient lemma

Fix coprime odd integers u,v>1. Put

    A(Y)=((Y^(uv)-1)(Y-1))/((Y^u-1)(Y^v-1)),
    Q(X)=A(-X)=((X^(uv)+1)(X+1))/((X^u+1)(X^v+1)).

Since gcd(Y^u-1,Y^v-1)=Y-1, their polynomial lcm divides Y^(uv)-1. Thus A is a monic integer polynomial, of degree D=uv-u-v+1=(u-1)(v-1)<uv, with constant coefficient 1. The same holds for Q, because D is even.

For 0<=n<uv, let r(n) count pairs (i,j) in nonnegative integers with iu+jv=n, and put r(-1)=0. A coefficient at n is r(n)-r(n-1), as follows from the formal power series expansion of 1/((1-Y^u)(1-Y^v)); the factor 1-Y^(uv) has no effect in this range. There is at most one representation for n<uv: two distinct representations differ by (kv,-ku), so one of them already has value at least uv. Consequently r(n) is 0 or 1, and the nonzero coefficients of A alternate +1,-1,+1,..., ending with +1 at degree D.

No external semigroup classification is needed for this lemma. The argument applies to composite u or v as well as to primes.

## 2. Every truncation is incompatible with a deficient cut

Take x=5^g with g>=1, and suppose Q(x) is an actual source factor whose full ordinary closure is D_Q. It is sufficient that x^(uv)+1 divide the actual five source with odd quotient. Indeed

    X^(uv)+1=(X+1) Q_u(X) Q_v(X) Q(X),
    Q_w(X)=(X^w+1)/(X+1),

is a factorization into integer polynomials. Thus x+1 is a companion source factor, and its ordinary prime roots and their entire descendant closure are disjoint from D_Q by ordinary valuation one in exact E.

The earlier deficient-cut theorem would give L=P(x), where P is a nontrivial exact leading truncation of Q, and

    L=2^(c+W(U)) 5^H(U) T,

with U nonempty and T the ordinary boundary product of the low prefix. Every ordinary row has positive 2-adic valuation. Hence W(U)>=1 and L is even. The direct c is harmless (in fact c=0 for Q(x), since Q(1)=1 modulo 2).

Let m be the number of retained nonzero coefficients of P.

* If m is odd, P(1) is odd because its nonzero coefficients are +/-1. Since x is odd, P(x) is odd, contradicting L even.
* If m is even, evaluating P at -1 gives the sum of a top segment of m alternating coefficients of A. It is zero. Thus X+1 divides P(X), so x+1 divides L. The integer R0=(x+1)/2 is odd and coprime to 5, and R0>1. Since L=2^(c+W(U))5^H(U)T, R0 divides T. At least one ordinary prime dividing the companion source factor x+1 is therefore an actual vertex of D_Q. This contradicts unique ordinary supply and the disjointness of the two complete source closures.

These cases exhaust all leading truncations. The sign of the first omitted coefficient and the location of the truncation are not needed after the earlier theorem supplies an exact truncation. The parity argument alone would not be enough; the companion factor is essential for the even case.

For clarity, no unsupported inference from gcd(Q(x),x+1)=1 to disjoint descendants is made. The latter disjointness uses the full exact E source-supply structure, not merely coprime root integers. The theorem should retain this actual-source hypothesis.

## 3. Scale law and direct valuations

For fixed u,v and fixed t>0, no deficient cut can occur for sufficiently large g. Therefore, with cutoff p<=5^(gt),

    liminf log_(5^g) S(D_Q,low) >= min(t,D),
    limsup log_(5^g) S(D_Q,high) <= max(D-t,0).

The empty-high-set case follows from the total charge identity. Q(5^g) is odd, has constant residue 1 modulo5, and has logarithm D*g*log5+o(g). Its full ordinary charge has the same leading logarithm because its abundance is between1 and2. The standard source factor x+1 has direct2 valuation1. Other quotient factors are odd. These bounded direct factors do not change the normalized limits.

The four source pieces have degrees 1,u-1,v-1,(u-1)(v-1); the degrees sum to uv. Their ordinary closures are disjoint, so their low-charge lower bounds can be added.

## 4. Prime-power composition and fixed K with at most two odd primes

Let K be a fixed odd positive integer with omega(K)<=2, and let e=Kg with g tending to infinity through actual solutions. The exact factorization is

    5^e+1=product_(d|K) Phi_(2d)(5^g).

For d=1, use the full binomial source-factor case. For d=p^i, use

    Phi_(2p^i)(X)=Q_p(X^(p^(i-1))).

For d=p^i q^j, with distinct odd primes p,q and i,j>=1, use

    Phi_(2p^i q^j)(X)=Q_(p,q)(X^(p^(i-1)q^(j-1))).

Both follow directly from the quotient formulas or the cyclotomic factorization. The rescaled g'=p^(i-1)q^(j-1)g tends to infinity. Its companion 5^(g')+1 divides the local source 5^(dg)+1 and hence the host 5^(Kg)+1 with odd quotient, so the preceding disjointness argument remains valid.

At the common cutoff p<=5^(te), the d-th packet has normalized full mass lambda_d=phi(d)/K and contributes at least min(t,lambda_d). Since K is fixed, there are finitely many packets and finitely many thresholds to combine. Thus

    liminf log S(D5,low)/(e log5)
         >= sum_(d|K) min(t,phi(d)/K).

The complementary upper bound is 1 minus this expression. The identity sum_(d|K)phi(d)=K verifies that the envelope never exceeds total normalized mass1.

## 5. Quantifier restrictions and remaining gap

The parameters u,v,K and each requested scale t are fixed before g tends to infinity. Neither the earlier Subspace Theorem threshold nor its polynomial dimension is uniform as u,v,K vary. It would be incorrect to choose an unbounded K=K(e) and use the displayed envelope without a separate argument.

The literal H2 filters do not force every exponent to have a fixed divisor K with omega(K)<=2 that gives a decisive contradiction. The source-scale law restricts where charge can be located; it does not provide an absolute exponent cap. Cases rendered impossible by small ordinary-prime repeated supply are simply vacuous cases of the theorem, not an assumption that u,v or g automatically satisfy the H2 filters.

This review establishes a valid new application of the prior fixed-polynomial deficient-cut alternative, not an independent verification of its p-adic Subspace Theorem proof. No flaw was found in the elementary polynomial/protection argument or its fixed-K composition.
