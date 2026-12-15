# Complement-gap principle: independently rebased multiple smooth prime rays
2026-12-15 JST. Paper-level continuation of mixed-ray-irrationality-20261215. The new result is an effective necessary condition on EACH complement of a selected ray, not just a bound on the minimum simultaneous next multiplier. It applies to arbitrary finite numbers of rays at independent cut positions, to finite actual odd-a H2 with source corrections, and to a selected unary terminal ray with an arbitrarily branching/infinite-leaf complement. No unrestricted absolute upper bound on X; dense multiple rays and general branch escape are not eliminated.

## 1. Input: one-sided rational separation
Use the previous all-size theorem for a finite or infinite increasing prime ray outside a fixed finite prime set S, multipliers m>=2 S-smooth. At start p, let theta=sum of inverse cumulative products (finite or infinite), alpha=p-theta. Let a positive rational ideal theta* have reduced denominator Q, and suppose delta=theta*-theta>0. Prior proof gives
    delta >= 1/[Q(2Q+1)L],
where L is explicitly bounded. In general set E_Q=|S|+sum_(l in S)v_l(Q), R_0=1,
    R_(j+1)=R_j(2Q)^(Q*p*R_j+1), j=0,...,E_Q,
and use L=R_(E_Q+1). If gcd(Q,prod S)=1 and Q(p-theta*) is divisible by all primes in S, the saturated reverse-deterministic graph allows the smaller L=(2Q)^(Q*p). This theorem also covers theta*>1 and finite ray length 0. In the latter cases its lower bound is merely weakened. No rational ideal state is asserted to be an actual prime.

For clarity define the positive integer
    J(p,Q)=p Q(2Q+1)(2Q)^(Q*p)                    (S={2,5}, saturated case).
Then a saturated rational ideal obeys delta/p>=1/J(p,Q). For a general rational denominator or unsaturated numerator replace the final power by the general R bound above. We will only need saturated H2 for the explicit simple formulas below.

## 2. Arbitrary independent cuts of multiple rays
Let b>=2 disjoint finite or infinite prime rays outside S={2,5}. Denote their initial primes p_i, tails theta_i and normalized values alpha_i=p_i-theta_i>0. Assume
    prod_i alpha_i = (C/D) E,                         (1)
where C is positive 2,5-smooth integer divisible by 10, D a positive integer coprime to 10, and E>=1. For H2 infinite limit E=1 and C=2^(H-1)5^W, with H>=8,W>=1 from fixed 3 and 313 including descendants. For finite actual odd-a H2 with all branch/leaf vertices in a complete prefix, same C,D and E=(1+2^(-a))(1+5^(-e)). This identity follows by telescoping normalized products in ordinary forests and using exact total abundance. No bound on D,b,p_i,multipliers or charge. We permit zero-length finite rays.

Choose any independent cut position k_l along EVERY ray l other than a selected index i. Write q_l=p_(l,k_l), M_l for cumulative product to that position, t_l for remaining tail at q_l (0 if finite and completed), and s_l for its next label if one exists (set s_l=infinity for completed rays, with reciprocal 0). Then
    alpha_l=(q_l-t_l)/M_l.
Define the rational lower ideal for alpha_i by
    beta_i=C*prod_(l!=i) M_l / [D*prod_(l!=i) q_l],
    Q_i=D*prod_(l!=i) q_l,
    theta_i*=p_i-beta_i.
Since numerator is smooth and denominator coprime to 10, Q_i is exact reduced denominator of beta_i and theta_i*. In actual H2, D consists of terminal roots and q_l distinct labels outside those roots; squarefreeness is not necessary for this identity. The numerator of beta_i is divisible by 10, hence the rational ideal is saturated. The EXACT relation is
    beta_i/alpha_i = E^(-1)*prod_(l!=i)(1-t_l/q_l).    (2)
If E>1 or any complementary tail is positive, beta_i<alpha_i and theta_i*>theta_i>=0 (strictly positive ideal). From Section 1 and inequality 1-prod(1-u_l)<=sum u_l for 0<=u_l<=1,
    1/J(p_i,Q_i) <= (theta_i*-theta_i)/p_i
      <= 1-E^(-1)+sum_(l!=i) t_l/q_l.                 (3)
Every t_l with a next row is <=2/m_next, and m_next*q_l=s_l+1. Thus
    BOX: 1/J(p_i,Q_i)
          <= 1-E^(-1)+2 sum_(l!=i) 1/(s_l+1).         (4)
If E=1 and every complementary tail is zero while ray i is infinite, (2) makes alpha_i rational, already impossible by previous irrationality theorem. For all infinite rays with b>=2, every complementary tail positive and no exceptional case occurs.

Important: the selected ray itself need NOT be cut at any large label. It is kept at its INITIAL p_i, no matter how far the other rays advance. This is what removes the selected ray's current size from the bound. Previous mixed simultaneous-gap inequality involved the product of ALL cumulative multipliers and only bounded the FIRST next label. Equation (4) deals with the entire COMPLEMENT of each individually selected ray, for independent cut times, using one-ray irrationality. It is much weaker as a numerical bound on the first next label in many cases; the new content is bounding a second distinct next label even when the first arbitrarily dominates.

For E=1, (4) implies
    min_(l!=i)(s_l+1) <= 2(b-1) J(p_i,Q_i).           (5)
For b=2 it gives a separate upper bound on the next label of each ray:
    s_2+1 <=2 J(p_1,D q_2),  s_1+1 <=2 J(p_2,D q_1).
There is no assertion that labels on the two rays are comparable at all times.

## 3. Second-successor theorem at every common cutoff
For infinite rays, choose B>=P0=max p_i and cut EVERY ray at its last label <=B (each exists). Each Q_i<=D B^(b-1). Set
    G(B)=2(b-1) J(P0,D B^(b-1)).
As J is monotone in positive p,Q, choose i to be the index of the least next label. Then (5) shows that the SECOND least next label plus 1 is <=G(B). Thus there are two distinct rays with their first labels above B below this explicit bound. In particular, the putative rational-product forest cannot have arbitrarily large common gaps in ALL BUT ONE ray while permitting the remaining ray to grow densely. This is not a proof that every ray has bounded next label in the b>=3 case.

The dependence exp(O(B^(b-1) log B)) for fixed D,P0,b is intentionally conservative. Unlike the earlier simultaneous gap bound, (5) for a fixed complement does not involve cumulative growth of the omitted ray. The magnitude of G is huge and does not eliminate dense rays or prove a uniform bound on their count.

## 4. Finite actual odd-a H2, no limit required
Use (1) with E=(1+2^(-a))(1+5^(-e)) and X,Y as in earlier reports. Because a>=Y, e>=X, 2^Y<5^X<2^(Y+1) and X>=1,
    1-E^(-1)<=E-1 < 4/5^X.
Hence at every independent cut
    1/J(p_i,Q_i) < 4/5^X+2 sum_(l!=i)1/(s_l+1).     (6)
If all other rays have terminated, 5^X<4 J(p_i,Q_i). (In a fully single-continuing-ray actual forest, the other source's entire root product may give a far smaller direct bound; we do not claim numerical superiority.) Otherwise, if
    5^X>=8 J(p_i,Q_i),
then min_(l!=i)(s_l+1) <=4(b-1) J(p_i,Q_i). In particular at a common cutoff B>=P0, whenever 5^X>=8 J(P0,D B^(b-1)), at least TWO distinct rays remain active beyond B and their second successor plus 1 is <=4(b-1) J(P0,D B^(b-1)). To prove: at least one must be active by (6) for any i if all are complete; choose i with smallest finite successor, treating terminated rays as infinity, then apply (6). For b=1 the complement is empty and (6) is already an X cap depending on prefix; no second successor claimed. This statement allows arbitrary lengths and exponents of the finite tails, but assumes initial prefix includes all branch/leaf vertices and fixed root subtrees. It does not constrain unbounded numbers of branch/leaf vertices outside such a given prefix.

## 5. Arbitrarily branching complement: an isolated unary terminal component
The argument actually only needs ONE isolated unary ray, not a finite-leaf complement. Consider either an infinite limit forest of exact abundance 2, or an actual finite odd-a H2 forest. Choose a complete finite subtree at p, followed by an arbitrary unary ascending terminal chain (finite or infinite) belonging to its own component. Let C0 be the smooth product of all rows in the subtree, i.e. its ordinary abundance is C0/p. The full contribution of this component is C0/alpha, alpha=p-theta. The complement forest is disjoint, and may have arbitrary leaves and branches. Write Fcomp for its total abundance, and Fpref=D0/A for the abundance of any finite downward-closed complement prefix. Here A product of active roots, D0 its smooth product, and r number of active roots (A=1,r=0 for empty prefix). In the H2 use a prefix containing fixed roots 3,313 and their descendants, both outside the selected nonfixed component; or more generally assume C0 D0/2 is a positive smooth integer divisible by 10. This ensures saturation, and is automatic in the stated H2 shape. For a selected component with no continuation which contains a fixed root do not claim this automatic condition; the general rational-shadow bound would still apply if needed.

Let E=1 in the limit or E=(1+2^(-a))(1+5^(-e)) in the actual case. Total abundance gives
    alpha=C0 Fcomp E/2,    beta=C0 Fpref/2=C0 D0/(2A).
If E>1 or prefix misses some complementary labels, beta<alpha. The ideal theta*=p-beta has exact denominator A and saturated numerator of beta. If E=1 and no labels missing, the selected infinite ray would have rational alpha and is impossible. Otherwise by Section 1
    1/J(p,A) <= (alpha-beta)/p <= 1-E^(-1) + (1-1/Ftail),
where Ftail=Fcomp/Fpref (same proof of (3)).

Let P be the least missing complement label (P=infinity if complete). Partition all missing vertices into disjoint ascending paths by selecting one missing child at each nonleaf that has any missing child. Path starts either consume a distinct active prefix root (at most r starts of this type), or are true smooth leaves. For finite or infinite forests this path decomposition works since every downward path eventually ends at finite smaller label, and each vertex has at most one selected parent. The entire path with first label u>=P contributes <=1+2/(u-1). For the smooth-leaf starts sum over all h>=1,w>=0 with 2^h5^w>=P+1. Put k=floor(log_5(P+1)). As in earlier uniform tail estimate, sum reciprocal path increments <=[4(k+1)+5/2]/(P-1). Indeed for each w<=k summing the h-tail contributes <=2/(P+1); for w>k the full geometric tail <=5/[4(P+1)], then use 2/(2^h5^w-2) <=2(P+1)/[(P-1)2^h5^w]. Add <=2r/(P-1) from the other starts. Since for any nonnegative x_i, 1-1/prod(1+x_i)<=sum x_i (also by limit for convergent infinite products), we obtain universally
    1-1/Ftail <= [2r+4 floor(log_5(P+1))+7]/(P-1).    (7)
This upper bound may exceed 1 for small P, which is harmless, and is 0 at P=infinity. It is independent of unknown complement size, leaf count, X, and branch factors.

Consequently, in the limit
    1/J(p,A) <= [2r+4 floor(log_5(P+1))+7]/(P-1),
and in the actual case
    1/J(p,A) < 4/5^X+[2r+4 floor(log_5(P+1))+7]/(P-1). (8)
If P is finite, k<=sqrt P because 5^k>=k^2+1 for every integer k>=0 by induction. Then RHS tail <=2(2r+11)/sqrt P, using P>=3 and P-1>=P/2. Thus in the rational limit, there is always a missing complementary label and
    P <= [2(2r+11) J(p,A)]^2.                         (9)
In the actual case with 5^X>=8 J(p,A), the complement cannot be complete and
    P <= [4(2r+11) J(p,A)]^2.                         (10)
This is an effective next-complement-label bound independent of X once X exceeds the displayed computable threshold, even for infinitely many complementary leaves or branches. It does NOT bound the selected component's initial p or all complementary active root products A. In the limit it applies whenever there is an isolated infinite unary terminal ray; if all infinite paths have infinitely many branching rows, this hypothesis fails. Both (9) and (10) are intentionally loose; sharper comparisons can solve (8) directly.

## 6. What is and is not resolved
These results are necessary conditions beyond the rational single-ray exclusion. In particular in every finite-leaf X-unbounded limit the number of rays b>=2 and the rational product forces a second bounded successor at every scale, or separately bounded next primes in both rays if b=2. No assumption of periodic multiplier words is made. The arbitrary-complement lemma does not assume finite total leaf count. The bounds depend on initial primes, terminal root product and/or active prefix root product. The remaining dense multi-ray rational products, growing active root products, and limits with infinite branching along every ray are NOT excluded. Therefore no numerical unconditional absolute upper bound on X/a, no complete H2/Erdos1052 solution, no Lean check or exhaustive novelty-priority audit.

Sources:
- Assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Previous one-sided rational separation and saturation: https://github.com/miracleyacchi-lab/open-math-research/tree/877c376df05339e23a3bf8ed31e3859db4428717/Erdos1052/Reports/mixed-ray-irrationality-20261215
- Previous mixed simultaneous-gap and compactness: https://github.com/miracleyacchi-lab/open-math-research/blob/f48999bca470054f083d060cd5e1cb96ac56255c/Erdos1052/Reports/odd-mixed-escape-20261215/PROOF.md
- Former ascent-prefix path estimate DEFICIT.md in https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Graham path comparison (prior dependency): https://www.fq.math.ca/Scanned/27-5/graham.pdf ; elementary comparison and smooth tail sum reproduced here.
