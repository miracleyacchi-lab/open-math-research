# Erdős 1052 — actual-order cyclotomic resultants, signed lattice residuals and divisor-weighted budgets

2026-12-04 JST. M: mathematical proof; C: executed exact arithmetic checks; O: original H2 OPEN. No absolute a,e,X bound claimed.

## 1. Domain and provenance

Work with the exact FiveSupport identity
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
P finite distinct ordinary primes outside {2,5}, a,e>=1. Unique incoming ordinary-prime supply and strictly decreasing child labels give disjoint complete ordinary-root trees D2,D5. Write h_v=v2(p_v+1)>=1, w_v=v5(p_v+1)>=0. Put X=v5(2^a+1)+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h. Exact source cancellation gives 2^Y<5^X<2^(Y+1), X>=1. Let c=log_5 2, so cY<X, 1/c=log_2 5<7/3 by 2^7>5^3. For every complete tree T, F(T)=prod_(v in T)(1+1/p_v) is strictly between 1 and 2.

Original H2 exact saved type re-read, blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 at ../../Research/legacy/phase9/target_H2.txt. Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Goal absolute uniform a bound, not a relative e cap. Starting ledger d3798f2755aa3f2192512f09f88ed3f6383ab07f (1923 lines). Source pointer and VERIFICATION.md read. Compared previous distinct-level-compression (e39217bec9bd50931bff5f03c4e04eab62756a72), newly synchronized modular-run-compression (0c52965c2936a26225765eadbc136fbf983175ab), cumulative-charge-frontier, root-local-compression, all-divisor and earlier lattice/ancestor/transfer budgets. Existing modular Sylvester nonvanishing at 2 for D5 and active-path norm mechanisms are inherited; new combination uses exact order of each root, arbitrary signed scale residual, unit-circle/binomial-root resultant bounds without an additional degree penalty, and a multiplicative divisor-weighted aggregate. New both-base exponent-prime projection at section 6. Not an exhaustive line-by-line archive reproof or literature-priority assertion. This turn web checked https://www.erdosproblems.com/1052 and google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/1052.lean (open), Subbarao--Warren (1966), DOI 10.4153/CMB-1966-018-4. No new external analytic theorem.

## 2. Exact local source index and active coefficient norm

Take any actual true-root tree T_i of D5 with root p. Define H=sum_tree h, W=sum_tree w. Let d=ord_p(5)/2. Because p divides 5^e+1, d is a positive integer dividing e, e/d odd, and p divides 5^d+1. The ordinary root is odd, so p<=(5^d+1)/2. Exact cancellation gives
p F(T)=2^H 5^W.
Since F(T)<2 and H>=1, we obtain W<d: if W>=d then 2^H5^W>=2*5^d>5^d+1, impossible. This uses the actual local order d, not an assumed bound on e.

Choose ANY integer scale u>=1. Write w_v=u j_v+delta_v with j_v>=0 integers and signed integer delta_v, and set R=sum |delta_v|, J=sum j_v, E=sum max(-delta_v,0). Nearest nonnegative multiples of u minimize R, but the proof works with any such choices. Define rational tree polynomials
f_v(Z)=2^h_v 5^delta_v Z^j_v prod_child f_q(Z)-1.
For each subtree clear its 5-denominators: P_v=5^E_v f_v, E_v=sum negative magnitudes in that subtree. The integer recurrence is
P_v=2^h_v 5^max(delta_v,0) Z^j_v prod_child P_q -5^E_v.
Then P=P_root satisfies P(5^u)=5^E p, degree J, and P mod2 is the nonzero constant 1. Positive leading coefficient follows by induction since all constant subtrees are actual positive labels. Mod2 constant property holds for arbitrary negative offsets because 5 is odd and h>=1.

Call a vertex active when its subtree contains some j>0; let L be the number of terminal vertices of the active tree (L=0 if no active vertices). Collapse inactive subtrees to their actual constant labels. At an active vertex absorb the inactive child constants into the multiplier; use alpha_v=2^h_v 5^max(delta_v,0) times these constants, alpha_v>=2. Define U_v=alpha_v prod_(active child) U_q+1; this majorizes the l1 norm of f_v. Combined multiplier product is <=2^H 5^sum delta_+, by exact cancellation in the collapsed inactive subtrees. Partition active vertices into paths by retaining one active child per nonterminal vertex; exactly L paths, ending at the L active terminal vertices. Along each path upward the U-values start at >=3 and grow by at least x->2x+1. The correction factors U/(U-1) telescope in their upper bound: product along length t is at most (2^(t+1)-1)/2^t<2. Multiplicative cancellation of child U's gives
**||P||_1<=2^(H+L)5^R.**                                   (1)
For J=0 this follows directly from the actual constant p and R=W, L=0. The key is a cost per active leaf, not per expanded row. This extends the previous active norm to signed offsets.

## 3. Two local inequalities valid at every chosen scale

### 3.1 Balanced source remainder; no irreducibility threshold

Assume 1<=u<=d. Let z be an integer nearest d/u (ties arbitrary), r=d-zu. Then z>=1, |r|<=u/2, z<=d/u+1/2. Set
T(Z)=5^max(r,0) Z^z+5^max(-r,0).
At 5^u it equals 5^max(-r,0)(5^d+1), divisible by p. Because P mod2=1 and T has its full degree and unit leading coefficient mod2, the fixed-degree Sylvester determinant is odd and nonzero. Explicitly, over F2 the map (A,B)->AP+BT with deg A<z,deg B<J has trivial kernel by degrees. For J=0 the determinant is P^z. Both polynomial evaluations vanish modp, so p divides the determinant. No prime-value irreducibility, positive-real-root or coefficient-size threshold needed.

For the absolute resultant use the roots of T, rather than a rowwise Hadamard bound. Their radius is 5^(-r/z), and the leading coefficient is 5^max(r,0). For any such root eta,
|P(eta)|<=||P||_1 max(1,|eta|)^J.
Multiplying over the z roots and including leading coefficient to power J gives
|Res(P,T)|<=||P||_1^z 5^(J |r|).
Thus by (1) and exact source cancellation,
W+c H-log_5 F(T) <= z[R+c(H+L)]+J |r|.                        (2)
This is an exact local logarithmic inequality; no added J from an estimate of the two-term norm of T. Since uJ=W-sum delta<=W+R, and log_5 F(T)<c, we obtain
W/2 < (z+1/2)R+c[(z-1)H+zL+1].
In particular
**u W < 2(d+u)R+c[(2d-u)H+(2d+u)L+2u]**.                  (3)
As L<=H and u<=d, this implies
**uW<4d R+6c d H.**                                        (4)
All hold for arbitrary chosen nearest-scale residuals, arbitrary distinct-level count and multiplicity, including J=0. They quantify a necessary distance from a favorable lattice without assuming such a lattice occurs.

### 3.2 Actual cyclotomic order; no remainder penalty

For ANY u>=1 (even u>d) put rho=2d/gcd(2d,u), m=phi(rho). Then ord_p(5^u)=rho, so p does not divide rho and Phi_rho(5^u)=0 modp. To see this, factor Z^rho-1 into monic cyclotomic factors; at the primitive rho-th root modulo p none of the proper-index factors can vanish. This includes rho=1. The polynomial Phi_rho is monic, all its complex roots have absolute value 1. By P mod2=1 the fixed-degree resultant with Phi_rho is odd and nonzero exactly as in section 3.1. It is divisible by p and its absolute value is <=||P||_1^m. Consequently
**W < m R+c[(m-1)H+m L+1].**                                (5)
This uses the actual local order, with every choice of scale, not only scales dividing e or global gcds. It can improve the balanced-remainder estimate when gcd(2d,u) is large or rho has many prime factors. In particular if u divides d and R=0 then m=phi(2d/u), so
**uW<2c u phi(2d/u) H<=2c d H.**                            (6)
Last inequality uses phi(2k)<=k. Equation (5) can also be summed over a union of complete trees with independent scales.

## 4. Exact local gcd and improved quadratic caps

For W>0 let g=gcd positive w_v, k=#positive vertices, C=W/(kg)>=1. Use u=g, delta=0, R=0, L<=H in (3). Since 1<=g<=W<d, we get the sharper
**gW<4c d H+2c g**                                         (7)
and the coarser gW<6c dH. Multiply (7) by W/g=kC and use k<=H:
W^2<4c d H^2 C+2c W.
Hence
**W<2c+2 sqrt(c d) H sqrt(C)**                              (8)
by completing the square and sqrt(A+c^2)<=sqrt(A)+c. Also W<sqrt(6c d) H sqrt(C).

In the actual full D5, for each charged tree use its own d_i,g_i,C_i. Set C_i=1 on uncharged trees. Write B=sum_all H_i sqrt(C_i), r_+=number of charged root trees. Sum (8), using d_i<=e:
**e<X+2c r_++2 sqrt(c e) B**                                (9)
when r_+>0 (uncharged trees may be included on RHS). Thus an explicit unconditional inequality in actual quantities is
**sqrt(e)<sqrt(c) B+sqrt(c B^2+X+2c r_+).**                  (10)
No bound on local level count is required.

For any C>=1 with actual C_i<=C in all charged trees, B<=Y sqrt(C), r_+<=Y, and cY<X. Hence
e<3X+2X sqrt(C e/c).
Put t=e/(C X^2). Since CX>=1, 1/c<7/3,
t<3+2 sqrt(7t/3).
If t>=15, then 3(t-3)^2-28t=3(t-15)^2+44(t-15)+12>0, contradiction. Therefore
**e<15 C X^2.**                                             (11)
The uncharged case e=X satisfies this too. As a separate weaker intermediate bound, e>=2X and coarser W_i<sqrt(6c d_i) H_i sqrt(C_i) yield e<24c B^2 and e<56 C X^2; (11) supersedes it. For internally single-level charged trees C_i=1 irrespective of repetitions or different values between trees, so e<15X^2, improving the previous distinct-level report's 346X^2. This is conditional on the actual normalized mean bound C, not a uniform bound on C.

If every charged local gcd g_i divides its actual d_i, the stronger aligned (6) gives W_i<sqrt(2c d_i) H_i sqrt(C_i). Then
e<X+sqrt(2c e) B<X+X sqrt(2C e/c).
t=e/(CX^2)<1+sqrt(14t/3). For t>=7, 3(t-1)^2-14t=3(t-7)^2+22(t-7)+10>0, contradiction. Hence
**e<7 C X^2** under this additional alignment condition. No proof of this alignment uniformly asserted.

For approximate lattices, (4) gives a further corollary: choose per charged tree ANY u_i<=d_i, R_i actual residual. Let A_i=W_i/(k_i u_i)>0. Then
W_i^2<d_i H_i A_i(4R_i+6cH_i).
If R_i<=D H_i and A_i<=A with D>=0,A>0 then for e>=2X, e<4A(4D+6c)Y^2. This permits arbitrarily many distinct levels near multiples, even when their exact gcd is 1. The actual residual conditions are not established uniformly.

## 5. All-divisor aggregate with a multiplicative gain

Write e=b v with b=2^v2(e) and v odd. For every divisor m|v put d=b m and A_m=Phi_(2d)(5). The identity 5^e+1=prod_(m|v) A_m holds. Every ordinary prime dividing A_m has exact order 2d: otherwise its even order is 2d0 with d0 a proper divisor of d and d/d0 odd, so it also divides 5^d0+1 and a distinct earlier cyclotomic factor, contradicting squarefreeness of the ordinary source. The only factor2 is at m=1 because v2(5^e+1)=1 and Phi_(2b)(5)=5^b+1. Thus the product Q_m of true ordinary roots of order 2d equals A_m for m>1, A_1/2 for m=1. Each of their complete trees is disjoint, across all packets.

Let D_m=b phi(m)=phi(2d). For m>1 use cyclotomic Mobius normalization:
A_m/5^D_m >= prod_(j>=1)(1-5^-j) >=1-sum_(j>=1)5^-j=3/4.
Hence log_5 Q_m>D_m-c since 3/4>1/2. For m=1 the same strict inequality follows from (5^b+1)/2>5^b/2. In particular every packet has nonempty ordinary roots.

Define B_m=sum_(roots order 2d) H_i sqrt(C_i), with C_i=1 on uncharged trees, B=sum B_m. Using the coarse gcd inequality W_i<sqrt(6c d)H_i sqrt(C_i) on charged trees and the exact log root mass <W_i+cH_i on all trees,
log_5 Q_m < (sqrt(6c d)+c) B_m.
Therefore
**B_m > (b phi(m)-c)/(sqrt(6c b m)+c)**, for EVERY divisor m|v. (12)
As c<1/2, denominator <(9/4)sqrt(d) (sqrt(3)<7/4), numerator >D_m/2, giving
B > (2/9) sqrt(b) sum_(m|v) phi(m)/sqrt(m).

The normalized divisor sum has the exact multiplicative expression
F(v)=v^(-1/2) sum_(m|v) phi(m)/sqrt(m)
    =prod_(q^j||v) [1+q^(-1/2)(1-q^(-j/2))].
Indeed for s=sqrt(q), q^-j/2[1+(1-1/q)sum_(r=1)^j q^(r/2)]
=s^-j+(1+s^-1)(1-s^-j)=1+s^-1(1-s^-j). Empty product v=1 is 1.
Consequently
**e F(v)^2 < (81/4) B^2 <=(81/4) Y sum_i H_i C_i.**           (13)
And when all C_i<=C, **e<(81/4) C Y^2/F(v)^2**. Take the minimum of (10),(11),(12),(13) as applicable; the divisor-weighted bound need not beat (11) for prime v, but incorporates a growing multiplicative gain when v has many small distinct primes. It applies to all exponent parities, no assumed bound on omega(v), root count, or repeated valuation levels. The exact per-packet form (12) is stronger than the simplified product bound. These are necessary budget inequalities; they do not show C or X is uniformly bounded.

## 6. Both-source prime-power order projection without prime-value irreducibility

This is an additional method that does not require D2 labels all 1 mod3 or any of the previous marked-word residue conditions.

Let beta in {2,5}, gamma=7-beta. An actual ordinary root p has ord_p(beta)=2d, and p|beta^d+1. Let ell be ANY prime other than beta dividing 2d; take any 1<=j<=v_ell(2d) and put
u=(2d/ell^j) ord_ell(beta).
This u is a positive integer, not required <=d. Since ord_ell(beta)|ell-1,
gcd(2d,u)=2d/ell^j, beta^u=1 modell, and ord_p(beta^u)=ell^j.
Also p>=2d+1>ell. For arbitrary own exponents b_v=uj_v+delta_v, j_v>=0 and signed integer delta_v, cross exponents t_v, define rational polynomials f_v=beta^delta gamma^t Z^j prod f_child-1, clear beta-denominators as before. The resulting P has P(beta^u)=beta^E p, and P(1)=beta^E p modell !=0. In characteristic ell,
Phi_(ell^j)(Z)=(Z-1)^phi(ell^j).
Hence the fixed-degree Sylvester determinant is nonzero modell: if AP+B Phi=0 with deg A<phi and deg B<deg P, coprimality forces Phi|A, then A=B=0. Degree of P may drop after reduction, without invalidating this argument. The polynomial Phi has full degree and is monic. Actual order gives Phi_(ell^j)(beta^u)=0 modp, so p divides the nonzero resultant. The conclusion
**log_beta p <= phi(ell^j) log_beta ||P||_1**                 (14)
holds without requiring P to be irreducible or to have a positive real root. The latter generality also applies to any integral encoding with P(beta^u)=beta^E p; in more general rational encodings the denominator must be a unit modell and modp.

For ordinary-tree compression put R=sum |delta|, T=sum t. Collapse inactive subtrees as before. For beta=2 the active plus majorants have multiplier at least1, not necessarily2, so along an active path length l the correction product is <=l+1 (growth x->x+1 starting at virtual1). For any active path partition let G=prod(l+1), including empty product1. Hence
||P||_1<=beta^R gamma^T G.
This norm proof does not need positive-real-root or prime-value argument. With S=sum b actual own-base charge and log_beta F(tree)<1, (14) yields
**S < phi(ell^j) R+(phi(ell^j)-1) T log_beta gamma+phi(ell^j) log_beta G+1.** (15)
Applies also to D5, where section 2 gives a stronger active norm. In D2 this supplies a local necessary residual/active path complexity budget at every exact scale dictated by every odd prime power of 2d. It is not an assumption that any such scale has uniformly small residual. This is the new binary companion; unlike the older mod3 marked-motif nonvanishing, it uses the exponent prime itself and requires no special residue conditions on individual vertices.

## 7. Verification, publication and remaining gaps

Two identical actual executions of audit.mjs (also repeated before publication with same outputs): 420 synthetic trees,1267 scales,1897 signed negative offsets,5948 polynomial evaluations and mod2 constants each,1267 norm checks,1235 exact balanced-binomial and 792 cyclotomic resultants,2027 odd determinant checks,3 local five-source closures and exact primitive packets/prime orders,7 actual-scale checks,4 actual gcd-scale checks (including zero-charge controls),100 exact formal geometric identities. Exact BigInt and fraction-free Bareiss. These small local closures are not full H2 solutions.

Two identical executions of projection_audit.mjs: 553 modular scales,436 actual modular-rank nonzero determinant checks,53 actual local prime-divisor/projected-order/vanishing-cyclotomic controls each,477 active path norms,424 arbitrary synthetic root controls,20000 exact quadratic polynomial identities supporting constants 15 and 7. Synthetic labels may be composite/repeated; tests check finite consequences and are not universal proofs.

Saved and read back:
- audit.mjs commit ee81cfff424de1cad6db60d1f022174a89a418fd blob 2e3c3636bf1e5e260cea441f71a3b76cab212c5f;
- verification.json commit 58a6ce4a4ae4f931ebebf2474c237c44c4301a37 blob 5c5a4fb05d7c4b373f2e557ce9c231ad2f5a42d5;
- projection_audit.mjs commit f8ec7d1073348b5aa8f91e4b3766d70e244ef97b blob 7312fbb66b9b564a0627a00c8c6ac0e45faf50bc;
- projection_verification.json commit 1dbe955df709c0e26c488095c28c70c62cf86973 blob b481c54d86187946f8b7c0e2f094d8e2b7a459f5.

Reproduce from this directory:
node audit.mjs > /tmp/order-weighted.json
cmp verification.json /tmp/order-weighted.json
node projection_audit.mjs > /tmp/order-projection.json
cmp projection_verification.json /tmp/order-projection.json

Local command-v lean/lake/elan/leanchecker returned absent. No new Lean kernel verification or axiom audit, no official submission, role change or old-repository writes. Original H2 and Erdős #1052 remain OPEN. This work improves relative caps and obtains actual order-weighted budgets and simultaneous lattice obstructions. It does NOT prove a uniform bound on a,e,X,C_i, arbitrary lattice residuals or active complexity; the next global step must address these unrestricted regimes rather than posit a bound. No new unitary perfect integer or progress-percentage claim.
