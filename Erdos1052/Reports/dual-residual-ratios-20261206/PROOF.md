# Dual cut residuals: reduced-ratio heights and cancellation budgets

2026-12-06 JST. M = mathematical proof (Sections 1--5 elementary, Section 6 invokes published logarithmic-form bounds); C = exact finite regression; O = original H2 remains open.

Start ledger: 98aad1f456991595882d2edb1d17bd130a801acb. Exact H2 saved source blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 fetched unchanged. Reviewed internal-cofactor-intervals (4cab3f645d49389453e8cdfc9055a16a90334da0), cut-lattice-rigidity (3245695788b18defc14721edd739b4852a04edbd), cut-residual-order, residual-product-packing, low-leaf-order-hull (49a21298152e46df46599c2c61aff25384e79395) and targeted prior ledger entries; source pointer, workflow and verification records read. This is targeted continuity, not a reproof of the entire archive or a literature priority claim. Public problem https://www.erdosproblems.com/1052 and Formal Conjectures still list open. No official checker, submission, assignment, role or old-repository operation.

## 1. Exact setting and the dual identity

Assume exact E:

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_P p,

with a,e>=1, and P a finite set of distinct ordinary primes outside {2,5}. Ordinary valuation one gives two disjoint complete source forests, with edges to the ordinary prime factors of p+1. Choose (beta,gamma,n)=(2,5,a) or (5,2,e), S the full selected source forest, and c=v_gamma(beta^n+1). Write H,W for sums of own and cross valuations, respectively, and F(J)=prod_(p in J)(1+1/p). Put

    d=n-H(S), k=c+W(S), t=gamma^k-beta^d.

The inherited exact transfer formulas give d,k>=1 and 1<gamma^k/beta^d=(1+beta^-n)F(S)<2. In particular t>0 and gcd(t,beta*gamma)=1. In binary d=Y,k=X; in five d=X,k=Y+1, with Y=floor(X log2 5), X>=1. These exact facts, not an a priori bound on X, are used below.

Let A be ANY ancestor-closed cut of S; I=S minus A is downward closed, a union of complete intrinsic trees. Define h=H(I),w=W(I), j=k-w>=0, and R=product of roots of I (empty product 1). Set V=beta^h gamma^w. Cancellation within I gives V=R F(I). Define reverse residual delta=V-R, and forward residual u=M(A)-beta^(n-H(A))=gamma^j R-beta^(d+h). If I is nonempty, delta>0. Always 0<=delta<V/2, 1<=u<beta^(d+h), gcd(u,beta)=1 and gcd(R,beta*gamma)=1. The central identity is

    u + gamma^j delta = beta^h t.                       (1)

The empty I is allowed by delta=0,u=t. The local proofs also apply to a complete forest with a relaxed transfer target 1<F(S)<gamma^k/beta^d<2, d>=1,k>=1,k>=W(S), without any claim it arises from an exact source.

## 2. Reduction, exact recovery and small-ratio counting

Let g=gcd(u,delta), x=delta/g,y=u/g,L=max(x,y). Since gcd(u,beta)=1, (1) implies g|t. Put q=t/g, so gcd(q,beta*gamma)=1. Direct substitution gives

    q beta^h = y+gamma^j x,
    q R = gamma^w y+beta^d x,
    h = v_beta(y+gamma^j x),                            (2)
    q V = gamma^w y+gamma^k x.

These formulas include I empty (x=0,y=1,g=t,q=1,h=w=0). If I nonempty, x,y>=1 and coprime. Also gcd(g,R)=1, since gcd(u,R)=1. Write t_R for the entire factor of t supported on the prime divisors of R, i.e. prod_(p|R) p^v_p(t). Then g divides t/t_R. From (2), q V<=2 gamma^k L, so

    L >= t_R V/(2 gamma^k),
    g >= t V/(2 gamma^k L).                            (3)

These are inequalities for the reduced ratio, not assumptions that either residual is small. In particular g can be arbitrarily large subject to its divisibility restriction.

For fixed host and fixed w,x,y, (2) determines h and q, then g,u,delta,R. The root product and complete intrinsic closures determine I uniquely (equivalently F(I) determines I by largest-prime symmetric-difference argument). Hence (w,x,y) injects the entire cut lattice. At fixed ratio x/y there are at most W(S)+1 cuts. More precisely, when two cuts have the same positive ratio and both h>=H0>=1, x,y are beta-units and (2) implies ord_(beta^H0)(gamma) divides their w-difference. The count is at most 1+floor(W(S)/ord_(beta^H0)(gamma)). For h>=H0 and L<=K with beta^H0>K^2, any two cuts with the same w must have the same ratio: the congruence y+gamma^(k-w)x=0 mod beta^H0 makes the cross-difference x1*y2-x2*y1 divisible by beta^H0, whereas its absolute value is <K^2 (or zero at K=1). Thus **all such cuts have distinct w**, and their total number is <=W(S)+1, no path hypothesis. These statements concern moving K and h, not a universal bound on W(S).

## 3. The two-source cancellation budget

For actual E the two terminal residuals are

    t_2=5^X-2^Y,  t_5=2^(Y+1)-5^X.

They are positive odd integers, t_2+t_5=2^Y and gcd(t_2,t_5)=1. For ANY independently chosen cuts of the two forests, their reduction factors g_2,g_5 divide the respective terminal residuals and are coprime. In particular cancellation in the two reduced ratios never uses a common prime. This does not assert that either terminal residual has bounded size.

## 4. Adjacent and frontier cancellation constraints

If p is an available vertex (a root of I), A'=A union {p}, I'=I minus {p}. Write b_p=v_beta(p+1), c_p=v_gamma(p+1), m_p=beta^b_p gamma^c_p and s_p=product of ordinary children of p, so p+1=m_p s_p. Then V'=V/m_p and R'=s_p R/p. The exact two recurrences are

    beta^b_p u' = u+gamma^j R/p,
    delta = m_p delta' + R/p.                         (4)

The first is also inherited from the adjacent-cut lemma; the second is its reverse version. Since gcd(u,M(A))=1 and gcd(delta',R')=1 (smooth mass coprime to all ordinary roots), (4) gives gcd(u,u')=gcd(delta,delta')=1, including I' empty. Thus g_A and g_A' are coprime divisors of t, and g_A g_A'|t. Apply (3) twice:

    **L_A L_A' >= t V V'/(4 gamma^(2k)).**              (5)

This controls both reduced ratios even when both forward and reverse residuals grow. In particular if both heights <=K, then V V'<=4 K^2 gamma^(2k)/t; equivalently m_p>=t V^2/(4 K^2 gamma^(2k)).

For r>=2 distinct available vertices p_1<...<p_r, let A_i=A union {p_i}, and use subscript i for each extension's data. The difference of the first recurrences in (4) implies gcd(u_i,u_l)|p_l-p_i: the remaining factor gamma^j R/(p_i p_l) is coprime to u_i. The difference of the second recurrences gives gcd(delta_i,delta_l)|p_l-p_i, since R/(p_i p_l) remains in the root product of I_i and I_l. In particular gcd(g_i,g_l)|p_l-p_i.

Define the integer

    J_B=prod_(i=2..r) lcm_(j<i)(p_i-p_j).

Then prod_i g_i <= t J_B. Proof: lcm_i g_i divides t. For each i>=2, gcd(g_i,lcm_(j<i)g_j) equals lcm_(j<i)gcd(g_i,g_j), divides lcm_(j<i)(p_i-p_j); multiply the gcd factors in the recursive lcm formula. (One may weaken J_B to the full product of pairwise differences.) Applying (3) to all extensions gives

    **prod_i L_i >= t^(r-1) prod_i V_i/(2^r gamma^(kr) J_B).**      (6)

Since V_i=V/m_i and prod_i m_i<=V (distinct vertices of I), prod_i V_i>=V^(r-1). The estimate is valid for arbitrary frontier geometry, not just true source roots. No universal cap on J_B or t asserted.

## 5. Large forward residual close to its maximum forces a simple complement

Let I be nonempty with ell genuine leaves, whose row multipliers are precisely p+1. For EVERY leaf p,

    delta/V=1-1/F(I) >=1/(p+1), hence delta >= V/(p+1).

The smallest leaf multiplier is <=V^(1/ell), since the product of all leaf multipliers divides V. Thus delta>=V^(1-1/ell). More precisely set z=V^(-1/ell). By concavity and monotonicity of f(s)=ln(1-exp(-s)) for s>0, sum log(1-1/(p+1)) over leaves is <=ell log(1-z), because the sum of their log multipliers is <=ln V. Hence

    delta/V >= 1-(1-z)^ell >= ell*z/(1+ell*z).

The last inequality follows from (1-z)^(-ell)>=(1+ell*z). Since F(I)<2, delta/V<1/2, hence ell*z<1, and delta>=(ell/2)V^(1-1/ell).

Put eta_A=1-u/(beta^h t)=(gamma^k/t)delta/V. If eta_A<=V^(-theta), theta>0, then delta/V <=(t/gamma^k)V^(-theta)<V^(-theta) and **ell<1/theta**. (Equivalently the weaker ell<=1/theta suffices.) Moreover every leaf multiplier is >=V/delta, and the mass of all vertices except any chosen leaf is <=delta. In particular theta>=1/2 forces exactly one leaf (if such a cut exists), hence I is one complete unary path; its nonleaf smooth mass is <=delta. This constrains a specified part of the large-u region, where u is very close to its own upper limit beta^h t. It is not a bound on the shape of every large-u complement, nor proof that such a regime must occur.

## 6. Published p-adic and real logarithmic-form bounds

### 6.1 Own charge versus the reduced height (all cuts)

For nonempty I use (2). If h=0 the claim below is trivial. If h>0 then x,y are both beta-units. If j=0, beta^h<=x+y<=2L proves the stated bound directly. If j>=1, set

    Lambda=(-x/y)*gamma^j - 1.

Lambda is negative and nonzero, and v_beta(Lambda)=h by (2). Invoke Yu, *P-adic logarithmic forms and group varieties III*, Forum Math. 19 (2007), 187--280, DOI 10.1515/FORUM.2007.009, in the form stated by Berczes, Hajdu, Luca, Pink, *Additive Diophantine Equations with Binary Recurrences, S-Units and Several Factorials*, Results Math. 78 (2023), 116, DOI 10.1007/s00025-023-01871-0, Lemma 3.1, formula (3.5). The actual PDF p.6 was inspected visually (zero-index page 5 of https://math.unideb.hu/sites/default/files/inline-files/un_eq_sum_factorial_sunit_2023_02_09-reviewed.pdf). For two rational numbers, field degree, local residue degree and ramification index 1, this gives

    v_p(Lambda) <= 19 (20 sqrt(3))^6 * p/(ln p)^2 * ln(2 exp(5)) * H1 H2 ln B,

where B>=max(j,3), H1>=max(h_abs(gamma),ln p), H2>=max(h_abs(-x/y),ln p), h_abs the absolute logarithmic height. Here B=max(j,3), H1=2,H2=2(1+ln L) are allowed; v_p(gamma)=v_p(-x/y)=0. Using 20sqrt3<35, beta/(ln beta)^2<8 for beta in {2,5}, and ln(2exp5)<6, the coefficient multiplying (1+ln L)ln B is <19*35^6*8*6*4<10^13. Thus

    **H(I) <= 10^13(1+ln L)ln(k+3).**                  (7)

In exact E, k<=3n+1. Hence ln L >= H(I)/(10^13 ln(3n+4))-1. For any fixed epsilon>0, cuts with H(I)>=epsilon*n have height at least exp(epsilon*n/[10^13 ln(3n+4)]-1); in particular no polynomial bound in n for their reduced ratio heights along n->infinity. No assumption of bounded absolute residuals or transfer. Does not prove there exist cuts of small height leaving large own charge.

### 6.2 Explicit transfer cancellation floor and adjacent-pair consequences

Use rational Matveev as in Languasco--Luca--Moree--Togbe (2025), Theorem 2.1, DOI 10.1007/s12188-025-00293-9 (publisher HTML theorem rechecked). In actual E d<=3k, d,k>=1. Since beta^d/gamma^k!=1, apply the two-log estimate with B=max(d,k)<=3k and bases beta,gamma. The constant 1.4*30^5*2^4.5*ln2*ln5 times (1+ln B) is <10^10 ln(4k+4), using 2^4.5<32, ln2<1, ln5<2 and 1+ln(3k)<=3 ln(4k+4). Put P(k)=(4k+4)^(10^10), a symbolic power, not expanded. Then

    t/gamma^k = 1-beta^d/gamma^k > 1/P(k).             (8)

Consequently (5) implies **L_A L_A' > V V'/(4 gamma^k P(k))**. As gamma^k<2 beta^n, if V,V'>=beta^((1/2+epsilon)n), then max(L_A,L_A')>beta^(epsilon*n)/sqrt(8 P(k)). Along any maximal chain of single-vertex cut additions, the region V>=beta^((1/2+epsilon)n) is an initial interval; no two consecutive cuts in it can both have height at most that bound. This conclusion includes high cross-charge regimes with small own-charge total, since V includes both own and cross charge. For a fixed height threshold K, two consecutive cuts with L<=K also force m_p>V^2/(4 K^2 gamma^k P(k)). No existence of a long initial interval assumed.

Likewise (6) and prod_i V_i>=V^(r-1) yield

    **prod_i L_i > V^(r-1)/(2^r gamma^k J_B P(k)^(r-1)).**

In particular if all r frontier extensions have L_i<=K, then

    (r-1)ln V < k ln gamma + ln J_B + r ln(2K) + (r-1)ln P(k).

Thus the cross-charge cost is paid only once in this multiway cancellation budget, but the actual prime-difference factor J_B is not bounded uniformly. No claim this inequality rules out all diffuse or concentrated forests.

## 7. Validation and remaining gap

The included audit.py was actually executed twice and outputs compared byte for byte. It uses exact integers and Fraction, with SymPy factorint to build small complete prime forests. Regression covers dual identities, gcd/height recovery, support factors of t, cross-source coprimality, adjacent and frontier recurrences and gcds, lcm-difference budgets, leaf mass inequalities, and reduced ratio counting. Numerical constant inequalities are exact integer checks; the published Yu and Matveev theorems are used as mathematical results, not proved by the test program. Finite arithmetic or locally admissible forests are not H2 solutions. Larger arbitrary integer R fixtures and relaxed transfer-target prime forests are explicitly distinguished from exact source examples. See verification.json for actual counts. No independent end-to-end implementation claimed. No local Lean/Lake available; no new kernel acceptance.

The new height bound excludes a small reduced-ratio-height mechanism of keeping large remaining own charge, and the cancellation budget also constrains high cross-charge complement mass. The near-maximum residual theorem restricts a particular large-u regime without assuming small absolute residuals. However the unrestricted reduced ratio heights, J_B, and the remaining large-residual regime are not bounded from above; neither a, e, X nor the entire conjecture is bounded/proved. Original H2 (the absolute bound on a under its full displayed premises) remains open. No completion-percentage increase.
