# Erdős 1052 — coprime-block no-carry decomposition and prime-power upper bounds

2026-12-02 JST. M = paper proof; C = executed exact arithmetic controls; O = open. Original H2 unchanged, absolute upper bound not proved. Start shared ledger blob `db71640befedbbf84919622bc5cb1e246fe66c18` was retrieved. Index and subsequent request hit HTTP 429. Prior prime-power ZIP SHA256 `e019a38e768f5dd940f7eaee4e017f6cfe52d33ec0c9a2dc34b29a9ccf9385ea` checked. Local paired_packet_growth, leaf_packing, transfer_no_carry, twin_mersenne_packets and prime_power_budget reports examined. The grouping identity and normalized envelopes are earlier results; the simultaneous floor-addition constraint, numerical threshold and block upper-bound consequence are the new derivation here. Novelty relative to unpublished work is not asserted. No new Lean proof or official submission.

## 1. Common exact balance and definitions

Assume positive a,e, finite distinct ordinary primes P (not 2,5), and

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.       (E)

The complete unique-supply forests D2,D5 and their exact cancellation identities are established in the prior integrated research (2e097d213e8b7e4447bcde38f84bdfc2da48dc40). Define F(S)=prod_(p in S)(1+1/p), h_p=v2(p+1), t_p=v5(p+1), X=v5(2^a+1)+sum_D2 t_p, Y=sum_D5 h_p, Z=Y+1. Then

    T2=5^X/2^Y=(1+2^(-a))F(D2),
    T5=2^Z/5^X=(1+5^(-e))F(D5),
    1<T2,T5<2, T2*T5=2.

Thus X>=1, Y=floor(log_2(5^X)), X=floor(log_5(2^Z)), Y<=a. For coprime p,b in {(5,2),(2,5)}, put l(n)=floor(log_b(p^n)), f(n)=n log_b p-l(n). Let R_(p,b)(n) be the maximum length r of a partition n=w_1+...+w_r into positive integers for which sum l(w_i)=l(n). Write R2(X)=R_(5,2)(X), R5(Z)=R_(2,5)(Z). These finite functions are defined without assuming an actual unitary perfect number.

## 2. General grouping and envelopes (reused identity, included proof)

For either source base p0 in {2,5}, write its exponent as b*u with b a power of 2 and u odd, B=p0^b. Choose any coprime decomposition u=g*v with g>1, gcd(g,v)=1. Group the cyclotomic packets indexed by d*f, f|g, for each d|v. Then the grouped factor is

    G_d=prod_(f|g) Phi_(2df)(B)=Phi_(2d)(B^g).

Indeed Phi_(2d)(B^g)=prod_(j|d)(B^(gj)+1)^mu(d/j); expand each B^(gj)+1 into its cyclotomic factors and use gcd(d,g)=1. The exponent of Phi_(2lf)(B) is sum_(l|j|d) mu(d/j), which is 1 iff l=d. There are tau(v) groups, their product is the source, and the ordinary descendants are disjoint by (E). In each group write R_d=G_d/(B^g)^phi(d), x=B^g. For a general packet with base x and index d, put c=d/rad(d), z=x^c and eps=mu(rad(d)). Then

    R_d=(1+1/z)^eps E',
    1-S <= E' <= 1/(1-S), S=1/[z(z^2-1)].

The bounds follow from the Mobius product over divisors of rad(d), separating j=1, and bounding the remaining increments by the odd geometric sum over j>=3. The product of (1-u_i) is >=1-sum u_i, and (1+u_i)^(-1)>=1-u_i. For z>=2, S<1/z^2 and S<1/(z+1). Hence

    1-1/x < R_d < x/(x-1), sign(R_d-1)=eps.             (1)

For eps=+1, the sharper R_d<=1+1/z<=3/2 also holds. If d=1 it is equality in the first comparison. Otherwise the least prime r|d has inverse sign; separate its factor 1+z^(-r) in the denominator. Other increments total at most z^(-r)/(z^2-1)<=z^(-r)/3. Thus their upper factor divided by 1+z^(-r) is at most 1/[(1+w)(1-w/3)]<1, w=z^(-r)>0. This proves the sharper bound. None of these identities assumes squarefreeness of the cyclotomic values.

## 3. Binary theorem (M)

Let a=b*u, u=g*v as above. In each group, W=v5(G_d)+sum t and H=sum h over its complete ordinary descendants. Cancellation gives F_d=2^H 5^W/G_d. Put U_d=R_d F_d=5^W 2^(H-bg phi(d)). The groups have sum W=X, product U=T2. Also 1<=F_d<=F(D2)<T2.

Suppose bg>=Y+1, hence x=2^(bg)>=2^(Y+1). By (1), U_d>1-1/x. If U_d<1 with W>0, its largest possible value below 1 is 5^W/2^(l(W)+1), where l(W)=floor(log2(5^W)). Its gap from 1 is at least 2^(-l(W)-1)>=2^(-Y-1), contradicting U_d>1-1/x. If W=0, powers of two below 1 are <=1/2, also impossible. Thus U_d>=1. On the other side, T2<=2-2^(-Y) since it is an integer over 2^Y, and

    U_d<T2*x/(x-1)<=2

because x>=2^(Y+1). This includes both e parities.

If W=0, then U_d=1 and F_d=1/R_d<x/(x-1)<=8/7 (Y>=2). The group contains packets d and d*q for any prime q|g; their radical Mobius signs are opposite. If W=0, both are pure. The positive-sign packet has normalized R in (1,3/2], and F>=1 forces its dyadic normalized multiplier >=2. Consequently F of that packet >=4/3, contradiction since all factors >=1 and 8/7<4/3. All groups therefore have W>=1. From 1<U_d<2,

    H-bg phi(d)=-floor(log2(5^W)),
    sum floor(log2(5^W))=Y.

The second equality follows by multiplying the U_d and using sum W=X. We have constructed a simultaneous no-carry partition of X of length tau(v). In particular

    tau(v)>R2(X)  =>  b*g<=Y.                          (B)

Taking g=q^m gives a bound on that prime power conditional on the complementary divisor count. The initial coarse bound Y+3 is superseded by Y. If (B)'s hypothesis holds for every prime-power block q^m||u and u>1, then a divides lcm(1,...,Y). No unconditional bound on X is asserted.

## 4. Five-source analogue (M)

Now e=b5*u5, b5 a power of 2, u5=g*v, g>1, gcd(g,v)=1. The grouped source G_d=Phi_(2d)(5^(b5*g)). Let H=v2(G_d)+sum h and W=sum t over its forest. G_d has no factor 5; its factor of 2 is at most 2, since v2(5^e+1)=1. Each G_d>2 (by the Mobius product or (1) with x>=5^3), hence has an ordinary root and H>=1. Sum H=Z, sum W=e-X. Put U=2^H 5^(W-b5*g*phi(d)); product U=T5. Assume b5*g>=X+1, hence x>=5^(X+1). If U<1, its distance below 1 is at least 5^(-floor(log5(2^H))-1)>=5^(-X-1), contradicting U>1-1/x. Also T5<=2-5^(-X), so U<T5*x/(x-1)<=2. By H>=1 and unique factorization U!=1. Therefore W-b5*g*phi(d)=-floor(log5(2^H)), and summing gives a no-carry partition of Z with tau(v) parts. Thus

    tau(v)>R5(Z)  =>  b5*g<=X.                         (F)

If the hypothesis holds for every prime-power block and u5>1, then e divides lcm(1,...,X).

## 5. Explicit upper bounds from multiple prime factors (M)

For binary let k=omega(u), r=R2(X), k0=floor(log2 r)+1. If k>k0, take g to be the product of the k-k0 largest full prime-power blocks of u. Its complementary factor v contains k0 distinct primes, so tau(v)>=2^k0>r. By (B), b*g<=Y. Each of the k0 remaining prime powers is <=g^(1/(k-k0)). Hence

    a=b*g*v <= Y*(Y/b)^(k0/(k-k0)) <= Y^(k/(k-k0)).    (Bcap)

Analogously if k=omega(u5)>k0=floor(log2 R5(Z))+1, e<=X^(k/(k-k0)). These upper bounds require no cap on the values of the prime factors or the leaf count. For a class of fixed X they bound the indicated many-prime-factor cases; the complementary cases with few primes or variable X remain open.

## 6. Additional split at v2(a)=1 (M, uses previously checked unary obstruction)

Let a=2s, s=g*v with g odd, gcd(g,v)=1. Assume g>=2Y+3, put g=2m+1, m>=Y+1. The group d=1 is the full subsource 2^(2g)+1, which splits into coprime factors A_±=2^g ±2^(m+1)+1. Their normalizations R_±=1±2^(-m)+2^(-g) satisfy R_±>1-2^(-Y-1); also T2 R_+<2. The latter holds even at the largest possible T2=2-2^(-Y) and smallest m=Y+1: multiplying by 1+2^(-Y-1)+2^(-2Y-3) gives 2-2^(-2Y-2)-2^(-3Y-3)<2. All other groups normalize by section 3. The same spacing argument gives 1<=U_±<2.

Both half budgets are positive. W_+=0 forces U_+=1 although R_+>1. If W_-=0, H_-=g, F_-=1/R_-. The minus factor is 5-free; the existing Lean-verified no_unary_uncharged_half theorem (UnaryArithmetic.lean in integration 2e097d2) implies its full ordinary forest has at least two leaves: one leaf would imply a single root equal to the 5-free half and unary closure. For a pure leaf 2^h-1, 1/(1-2^-h)<=1/R_-, so 2^-h<=2^-m-2^-g<2^-m. Thus h>=m+1 and two leaves consume >g, contradiction. Both positive. Replacing group d=1 by two halves therefore gives at least tau(v)+1 positive parts, all no-carry. Consequently

    tau(v)>=R2(X)  =>  g<=2Y+1 (g odd), if a=2s.        (H)

This is not merely the original no-carry result for two halves of the whole source: it applies to a subsource and all complementary cyclotomic groups simultaneously. For X=17, Y=39, R2=2. If s has k>=2 distinct prime factors, choose g as the product of the k-1 largest full odd prime-power blocks and v the smallest one. Then g<=79 and v<=g, so

    a<=2*79^2=12482.                                   (Example)

Both e parities are covered in this branch; the statement is conditional on X=17, a=2 mod4, and at least two distinct prime factors in s.

## 7. Large repeated prime factors in a=2s (M)

Let q^m||s, q>=2Y+3, v=s/q^m. Replace the d=1 group (the source 2^(2q^m)+1) by the two halves of 2^(2q)+1, and by packets Phi_(4q^i)(2), i=2..m. The halves satisfy section 6; each other packet has core M=2q^(i-1), x=2^M>=2^(Y+1) and normalizes to U in [1,2). Zero budget packets then have U=1 and F=(1+1/x)/(1+1/x^q), while all positive budgets contribute to the no-carry partition.

If W=0 for such a packet, its pure leaves 2^h-1 satisfy h>M, since F<1+1/x. Odd h>=M+1 (an even Mersenne exponent >2 is composite). If no leaf with h=M+1, each h>=M+3. In the path partition obtained by choosing one child per nonleaf, each path starts at a distinct leaf p and has F(path)<=(p+1)/(p-1), using upward label q' >=2p-1 and telescoping the ratio. Thus F<=1/(1-1/(3x)), from the geometric sum of 2^(1-h) over odd h>=M+3. But

    (1+1/x)(1-1/(3x))-(1+1/x^3)=(2x-3)(x+1)/(3x^3)>0,

contradicting F=(1+1/x)/(1+1/x^q). Therefore 2^(M+1)-1 is a prime leaf, and M+1 must be prime. Whenever q^(i-1)=1 mod3, M+1=2q^(i-1)+1 is a multiple of 3 greater than 3, impossible. Thus each such i consumes positive budget. Put E_q(m)=m-1 for q=1 mod3 and floor((m-1)/2) for q=2 mod3. All groups d>1 still have positive budgets by section 3. We obtain

    R2(X) >= tau(v)+1+E_q(m), for q>=2Y+3.             (P)

This reuses the previous forced Mersenne leaf argument but counts these positive packets in the *same* no-carry partition. In particular with X=17 and a=2s, q>=81 implies v=1; m=1 if q=1 mod3, and m<=2 if q=2 mod3. For odd e the preceding multiplicity bound Omega(s)<=2X then caps the complementary small-prime case q<=79 by a<=2*79^34. The only potentially unbounded forms in the fixed X=17 odd-e case are a=2q or a=2q^2 with q=2 mod3 in the latter case. They are not claimed to exist. Other X and all unrestricted a remain open.

## 8. Global lower-record corollary (M; uses earlier no-carry theorem)

For a=2 mod4 the prior transfer_no_carry_20261202 theorem gives R2(X)>=2. If a odd, 3 is a binary root. If 4|a, then 5 does not divide 2^a+1 and its ordinary root product is 2 mod3. One root p=2 mod3 supplies 3. In both cases 3 lies in D2, so T2>4/3. The condition R2(X)=1 is equivalent to a strict lower record of the fractional parts of X log2 5: a nontrivial no-carry split exists exactly when some smaller positive w has f(w)<f(X). Every record has T2<=T2(1)=5/4. Therefore R2(X)>=2 in ALL original H2 parity branches (using the prior paper theorem for v2(a)=1). Combine with the previous 45-row transfer-prefix X>=16 certificate and R2(16)=1 to obtain X>=17 for all original H2. This excludes infinitely many transfer values but does not bound X.

## 9. Verification actually performed

Commands from this directory:

    python audit.py > result.json
    python verify.py result.json > verification.json
    python audit.py > repeat.json
    cmp result.json repeat.json
    python verify.py repeat.json > verify_repeat.json
    cmp verification.json verify_repeat.json

Both executions of both programs produced identical bytes. `audit.py`: 210 grouped prime-power identities, 600 packet envelopes, 264 positive-packet bounds, 66,420 binary and 153,333 five-source integer-shift tests, 23,060 dynamic-program split checks, 120 transfer rows. `verify.py`: independent triangular integer division for 268 coprime-block identities (including composite g); independent bitset DP and direct enumeration of 131,070 small ordered compositions; 120 transfer rows; 7,260 binary and 16,917 five lower margin checks; 600 signed-half brackets; 9,997 pure-leaf arithmetic controls; 1,000 residual count checks. Verification status INDEPENDENT_GROUP_NO_CARRY_ACCEPTED. The initial large regression run hit a timeout, so the executed range was reduced to X<=120 and the stated smaller exact packet grids; the theorem is proved for all exponents, not extrapolated from the grids. The finite tests are not a proof of (E) for candidate integers or of H2. Lean/lake absent, no new Lean candidate asserted accepted, no new K count. Neither the prior integrated Lean build nor the upstream checker was rerun here.

Sources: shared ledger and prior reports at https://github.com/miracleyacchi-lab/open-math-agents/tree/research/erdos1052-shared-ledger/diagnostics/erdos1052-research ; previously checked UnaryArithmetic.lean at https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/UnaryArithmetic.lean ; earlier transfer_no_carry and prime_power_budget reports. No external analytic theorem is needed for new sections 2–7; section 8 explicitly reuses earlier paper and finite certificates. Original H2, general R2 children and absolute a/X upper bound remain O. No lease, assignment, beat/note or official submission change.
