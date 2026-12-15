# Forced frontier exits from cyclotomic root-product divisibility
2026-12-15 JST. Elementary all-size boundary obstructions, including every even binary 3-power layer, and an effective multiplicative-order cap for a complete congruence cut (using Matveev). This improves the preceding row-frontier-divisibility reduction; it does NOT bound the sizes of the forced boundary primes or solve the official H2.

## 1. Setting (same as previous report)
An actual single-five UPN n=2^a 5^e prod_P p, with a,e>=1 and P distinct ordinary odd primes outside 5, obeys
(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p.
Unique ordinary prime supply yields disjoint descending complete ordinary forests owned by disjoint source factors. Write p+1=2^h_p 5^w_p prod(children). For beta in {2,5} let E=a or e respectively, E=b*u, b=2^t, u odd. Take ANY q^j|u, q odd prime,j>=1; M=b*q^j,m=M/q,Q=(beta^M+1)/(beta^m+1), R the product of its ordinary root labels. Every such root has ord_p(beta)=2M and p=1 mod 2M, by unique supply (a smaller order would force the same ordinary prime in the denominator). See the previous report for nonempty root support. We consider even M throughout intended boundary/order results, and M odd also in the algebraic lemma below. For even M, if q!=5 then Q=R, because the quotient is odd and has no factor 5 for either beta. For beta=2,q=5,b=2 the direct packet charge is one; it is not included in R. For beta=5 Q is always coprime to 5.

Retain the root-connected cut G of ordinary labels 1 mod 2M. For p in G, set C_p the list of retained children and U_p the product of children outside G. Define
    B_p=(p+1)/(2 prod_{s in C_p}s)=2^(h_p-1)5^w_p U_p.
Then B_p=1 mod M. A nonempty cut has a terminal vertex with B_p=(p+1)/2>1. Call the cut complete when it has no exit (all U_p=1), equivalently it contains every ordinary descendant of its roots.

## 2. Exact gcd identity, not merely a lower bound
Put g=gcd_{p in G}(B_p-1), allowing zeros. The terminal vertex ensures g>0. Then
    g = gcd_{p in G} ((p-1)/2).                          (1)
Indeed any divisor z of g gives B_p=1 mod z. Starting at the terminal vertices and inducting upwards via p+1=2 B_p prod C_p gives p=1 mod 2z for EVERY retained vertex. Conversely if all p=1 mod 2z then dividing their row equations by 2 and reducing modulo z gives B_p=1 mod z. This proves equality of the gcds. In particular
    2g | R-1.                                         (2)
All roots individually are 1 mod 2g. This equality also characterizes nested cuts: for a multiple N of M the root-connected 2N cut equals G exactly when N|g. Include the convention that a root failing the stricter modulus is discarded; equality then implies all roots satisfy it.

For q!=5, Q=R. If q divided beta^m+1, the quotient Q would contain q by LTE, prohibited by repeated ordinary supply. Thus the denominator is coprime to q, and from
Q-1=beta^m (beta^(M-m)-1)/(beta^m+1), M-m=b*q^(j-1)*(q-1),
    v_q(g) <= v_q(Q-1) = j-1+v_q(beta^(q-1)-1).
In particular for a non-Wieferich q to base beta (last valuation one), v_q(g)=j exactly. At least one retained row has precisely that q-adic valuation of B_p-1. No claim that infinitely many non-Wieferich primes exist is needed.

## 3. Boundary-exit certificate (elementary)
Let M even. Then h_p=1 in G. If 5|M, B_p=1 mod M implies w_p=0 for every p in G. Since a terminal row has B_p>1, some U_p>1; hence a boundary is forced for either source.

Now gcd(M,5)=1, L=ord_M(5). Every boundary-free row (U_p=1) has B_p=5^w_p, so L|w_p (zero included). Let r be any odd prime dividing 5^L-1. All boundary-free rows have B_p=1 mod r. If r does NOT divide R-1, (2) implies there is some explicit retained row with B_p not 1 mod r, and it necessarily has U_p>1. This proves the arithmetic certificate
    ord_r(5)|L and r does not divide R-1
      ==> a boundary row with B_p != 1 mod r.           (3)

On the binary side beta=2 and q!=5, R=Q as above. Since Q-1=2^m*(2^(M-m)-1)/(2^m+1), if ord_r(2) does not divide M-m then r does not divide R-1. In particular define oddpart(k)=k/(k&-k) for a positive integer k. Because b is dyadic, it suffices that
    oddpart(ord_r(2)) does not divide q^(j-1)*(q-1).
For t>=2, ord_b(5)=2^(t-2) (from v2(5^w-1)=2+v2(w)). Thus the following witnesses force the stated row if the necessary divisibility in the last column fails:
    t>=4, r=13, ord_r(5)=4, ord_r(2)=12: 3;
    t>=5, r=313, ord_r(5)=8, ord_r(2)=156: 39;
    t>=6, r=11489, ord_r(5)=16, ord_r(2)=5744: 359;
    t>=7, r=2593, ord_r(5)=32, ord_r(2)=81: 81.
All orders and primality are certified exactly in check.py. In particular for t>=7, any COMPLETE binary cut requires 378027=81*13*359 | q^(j-1)*(q-1). For q outside {3,13,359,5}, this requires q=1 mod 378027. Multiple witnesses may refer to the SAME boundary row; no count of distinct exits from these witnesses is claimed.

## 4. Every even binary 3-power layer forces a boundary (no finite exponent search)
Take q=3, t>=1,j>=1. If j>=2, then 9|M, ord_9(5)=6, and r=31 has ord_31(5)=3, ord_31(2)=5. Therefore ord_31(5)|L but 5 does not divide M-m=2^(t+1)*3^(j-1). Certificate (3) forces a boundary row with B_p !=1 mod31. This excludes every j>=2 without any upper limit on t or j.

If j=1 and t>=5, use r=313: 13 does not divide M-m=2^(t+1), so that certificate forces a boundary. The only remaining t=1,2,3,4, j=1 are resolved exactly:
- t=1: Q=13, which is prime, and its child 7 fails residue 1 mod 2M=12.
- t=2: Q=241 is prime but 241+1=2*11^2, contradicting unique ordinary supply.
- t=3: Q=65281 contains prime 97, and 97+1=2*7^2, impossible.
- t=4: Q=4294901761 contains prime 193, whose child is 97; again 97+1 has repeated 7.
No actual UPN is asserted for any compatible shape. Thus every q=3 prime-power layer of an actual even binary exponent has a genuine boundary. The finitely many residual layers are rigorously reached by the symbolic two cases above, rather than by cutting off the exponent.

## 5. Effective order cap for ANY complete even cut (either source)
Assume a complete cut for even M; 5 does not divide M by Section 3. Let L=ord_M(5). All vertices have h=1. Every leaf has label p=2*5^w-1 with w a POSITIVE multiple of L, and these leaf exponents are distinct. The following path-cover estimate is the elementary Graham method, with smooth leaves instead of only Mersenne leaves. Choose one child at each nonleaf to partition the forest into disjoint ascending paths starting at distinct leaves. Along a path with first label p, every next label r>=2p-1, hence the sum of reciprocals on that path is <2/(p-1), by geometric comparison of p_i-1. The whole ordinary abundance F satisfies
    ln F <= sum 1/p < sum_{k>=1} 1/(5^(kL)-1)
         <= (25/16)*5^(-L) < 2*5^(-L).
Here use 5^L>=5 and sum a geometric progression. Since F<2,
    F-1 < 4*5^(-L).                                   (4)
This estimate is independent of forest width, depth, number of leaves and prime sizes. The forest is nonempty, hence some leaf and some positive five charge exist.

Write D=M-m, H=sum h, W=sum w. Exact cancellation QF=2^H5^W and Q<beta^D imply H,W<3M+1. Define
    S0=Q F/beta^D=2^H5^W/beta^D,
    S1=(1+beta^(-M))F=(beta^m+1)2^H5^W/beta^M.
S0 is not one: for beta=2, W>0; for beta=5, H>0. S1>1. A uniform exponent parameter for both forms is B=8(M+1), with ell=1+ln B. Use Matveev's positive rational product-form lower bound (degree one), as in Theorem 3 of Bravo-Herrera, Mathematica Bohemica 145 (2020), 19-32, https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf . With C=10^12, height parameters 1,2 for 2,5 and 2m+1 for beta^m+1 are sufficient, since its logarithmic height is <2m+1. The coefficient 1.4*30^6*3^4.5*2<C, and the two-base coefficient is smaller. Omit zero exponents if necessary. Thus
    |S0-1|>exp(-C ell), S1-1>exp(-C ell (2m+1)).
On the other hand normalization f=(1+beta^(-M))/(1+beta^(-m))<1 and (4) give
    |S0-1| <= F-1+beta^(-m) < 5 exp(-min(L,m)/2),
    S1-1 <= F-1+2 beta^(-M) < 6 exp(-L/2),
using L<=phi(M)<=M and ln2,ln5>1/2.

If L and m are both >=4C ell, the first upper/lower bounds contradict. Hence either L<4C ell or m<4C ell. In the second case 2m+1<9C ell, so the S1 lower bound exceeds exp(-9C^2 ell^2). Comparing with its upper bound excludes L>=20C^2 ell^2. Both cases prove the uniform necessary condition
    L < K [1+ln(8(M+1))]^2,   K=20*C^2=2*10^25.        (5)
Thus failure of (5) forces a boundary, even with completely arbitrary forest size. This part requires the cited transcendence theorem; Sections 2-4 are elementary.

## 6. Explicit cutoff uniform in dyadic base AND multiplicity for each fixed q
For q!=5 set lambda=v_q(5^(ord_q(5))-1). The elementary prime-power order lift gives L>=q^max(0,j-lambda); also L>=b/4 for t>=1. Thus M<=4 q^lambda L^2. From (5), with D0=4 q^lambda K^2,
    M < D0(4+ln M)^4.
Set J=4+ln D0. For y=(M/D0)^(1/4)>=1 we get y<J+4 ln y. For y>=64, 4 ln y<=y/2 (monotonic ratio), so y<2J; for y<64 the same upper bound follows from J>32. Hence
    M < 16 D0 (4+ln D0)^4.                            (6)
This is a genuine finite cutoff for the boundary-FREE shape, independent of t and j, at any fixed q. For q=3, lambda=1, the bound is <2*10^61 (the binary case already has the much stronger elementary result). For varying q there is no absolute cutoff claimed. Also among q occurring in complete cuts of M<=Z, q must divide 5^L-1 for some L<K[1+ln(8(Z+1))]^2. Thus at most O(log^4 Z) distinct such index primes, by summing the number of prime divisors of 5^k-1 for k up to that cutoff; effective but huge constant. This is an exceptional-index counting statement, not a restriction on the indices of actual UPNs with exits.

## 7. Limits and sources
Forced exits are genuine unconditionally necessary features of the indicated packets. They do NOT imply a small weighted boundary product, and do NOT bound a, e or X absolutely. In particular a single huge boundary prime can satisfy the row constraints, and the certificates cannot be used to count distinct rows when several witnesses coincide. No H2 closure, Lean formalization, or novelty-priority claim.
- Prior report https://github.com/miracleyacchi-lab/open-math-research/tree/145801edfe9ce10e215b6645a052fd5e8473fba8/Erdos1052/Reports/row-frontier-divisibility-20261215 .
- Related root-leaf multiplicative-order constraints https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/prime-index-root-mass-20261215/PROOF.md (previously read).
- Graham (1989), https://www.fq.math.ca/Scanned/27-5/graham.pdf (ascending path method); proof of the needed smooth-leaf bound given above.
- Matveev rational positive product form, Bravo-Herrera Theorem 3, PDF cited above, live retrieved.
- Official H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 .

## 8. Verification
Two byte-identical runs of check.py certify the four modular witnesses and r=31, the four residual q=3 layers, 78 q-adic source-quotient identities, and exact row/cut identities for 386 source-blind admissible ordinary trees and 3451 congruence cuts, including 16 complete even cuts and 777 witness instances. These controls are not UPNs or an exhaustive search over exponents. Matveev is used as a cited mathematical theorem, not numerically tested. SHA256SUMS binds the files.
