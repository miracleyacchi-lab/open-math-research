# Simultaneous cancellation on arbitrary Boolean families of cuts

2026-12-06 JST. **M: elementary mathematical proof. C: exact finite regression recorded separately. Original H2 and Erdős #1052 remain open. No new Lean kernel acceptance.**

Starting repository snapshot: `c0849779b58cad018e05b81061345c8d1baaaefb`. Starting ledger blob: recorded in `verification.json`. Exact H2 source: `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`. Prior result used and checked directly: [dual-residual-ratios](../dual-residual-ratios-20261206/PROOF.md), blob `5dac68adc5f86e55c0fc3d527bc807898b601876`. The present proof reproduces the elementary identities it needs. It does not use the earlier Yu/Matveev bounds, conjectural small residues, bounded branching, or a fixed transfer exponent.

## 1. Scope and exact definitions

Assume integers `a,e >= 1` and a finite set P of distinct primes outside `{2,5}` satisfy

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]

This is the exact equation for a unitary perfect integer with all odd prime exponents other than that of 5 equal to one. **It is a restricted class of the full conjecture. No assumption that e is odd is made.** The saved H2 contains the implication `Odd e -> e % 6 = 1`, not the premise `Odd e`.

Ordinary-prime valuations on the right of (E) are one. Thus each ordinary prime is supplied exactly once, with multiplicity one, by a source `2^a+1`, `5^e+1`, or a row `p+1`. If an ordinary prime q divides p+1, then q<p. Consequently these dependencies form two disjoint finite forests. Every component has a source root; there are no ordinary-prime collisions or cycles.

Choose `(beta,gamma,n)=(2,5,a)` or `(5,2,e)`, with complete forest S. For a vertex p put

\[
b_p=v_\beta(p+1),\quad c_p=v_\gamma(p+1),\quad
m_p=\beta^{b_p}\gamma^{c_p}.
\]

Its ordinary children have product s_p and `p+1=m_p s_p`. Put H(J)=sum of b_p, W(J)=sum of c_p, and F(J)=product of (p+1)/p over J. If c is the gamma-adic valuation of the source, put

\[
d=n-H(S),\qquad k=c+W(S),\qquad t=\gamma^k-\beta^d.
\]

Telescoping gives `gamma^k/beta^d=(1+beta^(-n))F(S)`. The corresponding two source ratios multiply to 2 and each exceeds 1. Therefore each lies strictly between 1 and 2. Since H(S),c,W(S) are nonnegative integers, this also proves d,k>=1 (d<=0 would give an integer strictly between 1 and 2). In particular t>0 and gcd(t,10)=1.

Let A be any ancestor-closed cut of S, and I=S\A its complement, a union of complete trees. Write

\[
h=H(I),\quad w=W(I),\quad j=k-w,\quad
V=\beta^h\gamma^w,\quad R=\prod_{p\text{ root of }I}p,
\]
\[
\delta=V-R,\qquad u=\gamma^jR-\beta^{d+h}.
\]

Here V=R F(I). Because F(I)<=F(S)<gamma^k/beta^d, u>0, and delta>=0, with equality exactly when I is empty. Also j>=0 and gcd(u,beta)=1. Direct calculation gives

\[
u+\gamma^j\delta=\beta^h t.\tag{1}
\]

Define

\[
g=\gcd(u,\delta),\quad x=\delta/g,\quad y=u/g,\quad L=\max(x,y).
\]

Then g divides t, since g is coprime to beta. Thus gcd(g,10)=1. The identity

\[
(t/g)V=\gamma^w y+\gamma^k x\le 2\gamma^kL
\]

proves

\[
L\ge\frac{tV}{2\gamma^k g}.\tag{2}
\]

Empty complements are included: delta=0, u=g=t, x=0, y=L=1.

## 2. Independent cut choices and their collision integers

Take any r>=1 distinct available vertices p_1,...,p_r, namely roots of I. For every subset B of `[r]`, A_B=A union {p_i:i in B} is a valid cut. Write its data with subscript B, and put

\[
m_B=\prod_{i\in B}m_{p_i},\qquad
F_B=\prod_{i\in B}\frac{p_i+1}{p_i}.
\]

Removing a root and promoting its ordinary children gives

\[
V_B=V/m_B,\qquad R_B=R\prod_{i\in B}s_{p_i}/p_i,
\qquad Z_B:=m_B\delta_B=V-RF_B.\tag{3}
\]

All Z_B and RF_B are integers. No modular inverse of a root prime is needed below.

**Lemma 1 (arbitrary two-cut cancellation).** If F_B/F_C=A_0/B_0 is in lowest positive terms, then

\[
\gcd(g_B,g_C)\mid |A_0-B_0|\quad(B\ne C).\tag{4}
\]

Proof. A common divisor z of g_B and g_C divides Z_B and Z_C. Therefore it divides

\[
B_0Z_B-A_0Z_C=(B_0-A_0)V.
\]

But z divides t and is coprime to V, which is a product of powers of beta and gamma. Cancel V to obtain (4). This argument remains valid when a prime divisor of z equals one of the changed root primes.

The rational numbers F_B are distinct: take the largest prime in B symmetric-difference C. In the putative equality of products, it occurs on a denominator side and cannot divide any numerator q+1 with smaller odd prime q. Thus A_0!=B_0. Common coordinates cancel, so (4) depends only on the two disjoint sets U=B\C and W=C\B.

For an integer s with 1<=s<=r, take disjoint U,W subsets of `[r]` and define the positive integer

\[
D_s=\operatorname{lcm}_{\substack{U\cap W=\varnothing\\
1\le |U|+|W|\le \min(2s,r)}}
\left|\operatorname{num}\frac{F_U}{F_W}
-\operatorname{den}\frac{F_U}{F_W}\right|.\tag{5}
\]

Numerator and denominator in (5) are reduced. This is a finite definition for every frontier; it is not a claim that D_s is uniformly bounded. Distance-one differences equal 1. For distance two, the differences divide respectively p_i+p_j+1 and |p_i-p_j|. Hence, for r>=2, D_1 divides

\[
E=\operatorname{lcm}_{i<j}\bigl(p_i+p_j+1,\ |p_i-p_j|\bigr).
\tag{6}
\]

We do not identify the integers D_1 and E; reduction can make D_1 smaller.

## 3. Main theorem: prime-power cancellation and Hamming balls

Let N=2^r and define

\[
B(r,s)=\sum_{j=0}^{s}\binom rj,\qquad
q_s=\left\lfloor\frac{N}{B(r,s)}\right\rfloor,
\qquad c_s=\gcd(t,D_s).
\]

**Theorem 2. For every frontier, every r>=1 and every 1<=s<=r,**

\[
\boxed{\displaystyle
\prod_{B\subseteq[r]}g_B\ \mid\
t^{q_s}c_s^{N/2-q_s}.}\tag{7}
\]

There is no assumption on the sizes of a,e,t,D_s, the primes, absolute residuals, or reduced heights. Since B(r,s)>=r+1>=2, all exponents in (7) are nonnegative integers.

Proof. Fix a prime ell dividing t, set a_ell=v_ell(t) and b_ell=min(a_ell,v_ell(D_s)), and define

\[
\mathcal C_j=\{B\subseteq[r]:\ell^j\mid g_B\}
\qquad(1\le j\le a_\ell).
\]

No two adjacent subsets lie in C_j, because (4) gives gcd(g_B,g_C)=1 at distance one. Pair all subsets along one fixed coordinate to obtain `|C_j|<=N/2`.

For j>b_ell, two distinct elements of C_j cannot have Hamming distance <=2s. Otherwise (4) would make ell^j divide one of the integers in (5), hence D_s, contrary to j>v_ell(D_s). The Hamming balls of radius s around the elements of C_j are therefore disjoint. Each ball contains B(r,s) subsets. Thus `|C_j|<=q_s`. This counting proof also covers 2s>=r; no two distinct centers are possible in that case.

Finally,

\[
v_\ell\left(\prod_Bg_B\right)
=\sum_{j=1}^{a_\ell}|\mathcal C_j|
\le b_\ell N/2+(a_\ell-b_\ell)q_s.
\]

The last expression is exactly the ell-adic valuation of the right side of (7). Apply this at every prime divisor of t. There are no other prime divisors of the left side. This proves the integer divisibility, not only a real-valued inequality.

For radius one and r>=2, the explicit, slightly weaker version obtained from (6) is

\[
\prod_B g_B\mid
t^q\gcd(t,E)^{N/2-q},\qquad
q=\lfloor 2^r/(r+1)\rfloor.\tag{8}
\]

For example, r=4 gives q=3. When gcd(t,E)=1, (8) permits a total cancellation product dividing t^3, compared with t^8 from adjacent pairs alone. This is a conditional comparison of the two universal formulas, not an assertion that every actual frontier has gcd(t,E)=1.

## 4. A complementary bound from every two-dimensional face

For r>=2 put

\[
E_{ij}=\operatorname{lcm}(|p_i-p_j|,p_i+p_j+1),\qquad
E_0=\gcd_{i<j}E_{ij},\qquad c_0=\gcd(t,E_0).
\]

**Theorem 3.**

\[
\boxed{\displaystyle
\prod_Bg_B\mid (tc_0)^{N/4}.}\tag{9}
\]

Proof. On a face with changed roots p_i,p_j the four cancellation factors have coprime adjacent pairs. Their two diagonal gcds divide respectively p_i+p_j+1 and |p_i-p_j| by (4). These diagonal gcds are themselves coprime, and their product divides gcd(t,E_ij). The product of all four factors is their lcm times the product of the diagonal gcds; the lcm divides t. Thus the face product divides `t*gcd(t,E_ij)`. Partition the cube into N/4 such faces. The resulting global product divides this bound for every pair i,j; take the gcd of those bounds to get (9).

Theorems 2 and 3 can both be used. In particular a large lcm in Theorem 2 need not force a large gcd in Theorem 3.

For r>=3 there is also a useful unconditional restriction on c_0. Let f(x)=x(x+1). Each E_ij divides |f(p_i)-f(p_j)|, so c_0 divides their common gcd. The identity

\[
(p_i-p_k)(f(p_i)-f(p_j))
-(p_i-p_j)(f(p_i)-f(p_k))
=(p_i-p_j)(p_i-p_k)(p_j-p_k)
\]

shows that c_0 divides every three-point Vandermonde product. Since c_0 is odd, write z_i=(p_i-1)/2 to conclude

\[
c_0\mid\prod_{u<v\in\{i,j,k\}}|z_u-z_v|.
\tag{10}
\]

For any three chosen z-values with spread W, the product is at most W^3/4. Thus c_0<=W^3/4. This controls the common exceptional factor by relative differences, but W itself has no uniform bound here.

## 5. Consequence for reduced ratio heights

Put M=product of m_p over the r available vertices. Every m_p occurs in exactly half the subsets, hence

\[
\prod_BV_B=V^N/M^{N/2}.
\]

Multiplying (2) over the cube and using (7) gives

\[
\boxed{\displaystyle
\left(\prod_BL_B\right)^{1/N}
\ge
\frac{t^{1-q_s/N}V}
{2\gamma^k\sqrt M\,c_s^{1/2-q_s/N}}.}\tag{11}
\]

At least one cut has height at least this geometric mean. Likewise (9) gives

\[
\left(\prod_BL_B\right)^{1/N}
\ge\frac{t^{3/4}V}{2\gamma^k\sqrt M\,c_0^{1/4}}.\tag{12}
\]

These are exact simultaneous bounds for arbitrary independently removable frontiers, including internal frontiers and empty final complements. They use both forward and reverse residuals, so growth of a common divisor cannot be treated as free cancellation at every cut.

## 6. What this proves, and what remains open

The new content is a bound on the number of cuts sharing each prime-power level of a cancellation factor, with arbitrary frontier size and arbitrary Hamming radius. The integer collision moduli are explicit; their smallness is not assumed. Independent mathematical reviews checked both the source identities and the valuation-layer proof.

This result still does **not** supply an upper bound on a,e,X or on the heights L_B. If c_s=t, (7) reduces to the previous adjacent-pair budget t^(N/2). Even when c_s is small and (11) is strong, a large reduced height is possible and is not a contradiction. A further argument must bound actual collision moduli/ratio heights, force a quantitatively incompatible distribution of them, or use the full joint source balance in another way. No such argument is supplied here.

The companion verification distinguishes actual small source forests, known exact (E) examples outside H2, and relaxed complete forests that are not claimed to come from source equations. Finite tests support implementation checks; the proof above establishes the quantified statements. No official submission or assignment change is made.
