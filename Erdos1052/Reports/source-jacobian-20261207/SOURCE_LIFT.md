# Full source lifts: uniform logarithmic derivative excess and simple contact

2026-12-07. Repository baseline `348fdcd461456f04e40f2b330acefa65075764ce`; worktree `/workspace/scratch/82fca10a0566/erdos-polynomial-degree`. Earlier completed manuscripts are unchanged.

## 1. Outcome and exact setting

A uniform bound is obtained from the genuine complete rows and unique ordinary supply:

\[
0\le\epsilon_F(2)<\frac{197}{24},
\qquad
\epsilon_F(z):=z\frac{A_F'(z)}{A_F(z)}-H_F,
\quad z\ge2.                                      \tag{1}
\]

Here `F` is any finite genuine ordinary prime forest, `A_F` is the product of its root polynomials, and `H_F` is the sum of its binary row exponents. The bound is independent of the size, depth, branching, degree, five-charge, and prime labels of the forest. It does not use an assumed bound for any of these quantities.

For the literal H2 range `e≥41`, `8∤e`, both source discrepancies

\[
E_2(Z)=S_2(Z)-(Z^a+1),\qquad
E_5(Z)=S_5(Z)-(5^e+1)
\]

have **exactly a simple factor `Z−2`**. Their derivatives at 2 have opposite signs, with the quantitative binary estimate

\[
E_2'(2)<-\frac7{48}(2^a+1)<0,
\qquad E_5'(2)>0.                                \tag{2}
\]

There are also monotonicity, curvature, and integral versions, proved below. These do not give an upper bound for `a`. After multiplication of the two source lifts, the degrees cancel exactly and the integral identity returns the original ordinary abundance. No value identity at 2 is promoted to a polynomial identity.

An ordinary prime means a prime other than 2 and 5. Assume the exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,                       \tag{E}
\]

where `P` is a finite set of distinct ordinary primes. Its ordinary valuations give complete child factorizations and unique supply:

\[
p+1=2^{h_p}5^{w_p}\prod_{q\in C(p)}q,
\quad h_p\ge1,\quad w_p\ge0.
\]

The same forest hypotheses, without the two sources or either hub budget, suffice for Sections 2–4. Children are smaller than their parent, and each ordinary prime has at most one parent. The specialized tree polynomials are

\[
F_p(Z)=5^{w_p}Z^{h_p}\prod_{q\in C(p)}F_q(Z)-1.
\]

For the complete subtree `T_p`, induction gives

\[
F_p(2)=p,\qquad \deg F_p=H(T_p),\qquad
\operatorname{lc}(F_p)=5^{W(T_p)}.
\]

The all-branches root-disk theorem and prime-core irreducibility are compatible with everything below; the derivative bound itself is proved directly from the true row recursion and prime labels.

## 2. Exact logarithmic derivative formula

For real `z≥2`, all `F_p(z)` are positive and strictly increasing. This follows inductively from the recursion and `F_p(2)=p>0`. Put

\[
L_p(z)=z\frac{F_p'(z)}{F_p(z)},\qquad
b_p(z)=1+\frac1{F_p(z)}.
\]

Differentiating a row gives the exact recursion

\[
L_p(z)=b_p(z)\left(h_p+\sum_{q\in C(p)}L_q(z)\right). \tag{3}
\]

For a vertex `v` in a forest `F`, let `\mathcal A_F(v)` be the unique path from `v` to its root, including both endpoints, and set

\[
B_v(z)=\prod_{u\in\mathcal A_F(v)}b_u(z).
\]

Expanding (3) from the roots yields

\[
z\frac{A_F'(z)}{A_F(z)}
=\sum_{v\in F}h_vB_v(z),
\qquad
\epsilon_F(z)=\sum_{v\in F}h_v(B_v(z)-1).             \tag{4}
\]

Thus `ε_F(z)>0` for a nonempty forest, and `ε_F=0` for the empty forest. Each factor `b_u(z)` strictly decreases, so `ε_F(z)` strictly decreases for a nonempty forest.

The identity also shows what is being bounded. It is the difference between the logarithmic derivative and the degree, rather than the logarithmic derivative itself. The latter contains the generally unbounded term `H_F`.

## 3. Uniform bound at the fixed evaluation point 2

### 3.1 A bound for each ancestor path

On an ascending path beginning at a vertex `v`, ordinary row divisibility gives successive labels `p_{j+1}≥2p_j−1`. Consequently

\[
p_j\ge 2^j(v-1)+1.
\]

The product along any finite such path satisfies

\[
\prod_j\left(1+\frac1{p_j}\right)
\le\frac{v+1}{v-1+2^{-k}}
<\frac{v+1}{v-1},                                  \tag{5}
\]

where `k` is the number of edges; the middle expression comes from telescoping the minimal sequence `2^j(v−1)+1`. For a nonempty forest, applying (5) to the actual ancestor paths in (4) gives

\[
\epsilon_F(2)<2\sum_{v\in F}\frac{h_v}{v-1}.         \tag{6}
\]

For the empty forest both sides in (6) are zero, so that intermediate inequality is an equality instead. The final bound (8) covers the empty forest as stated.

### 3.2 Accounting for all vertices by distinct actual leaves

Choose one child of every nonleaf. The selected edges partition the forest into disjoint paths, each starting at a distinct **actual leaf**. Consider one such path with increasing labels `p_0=ℓ,p_1,…,p_k`, and write `h_j=h_{p_j}`. The complete parent row gives

\[
p_j+1\ge2^{h_j}p_{j-1},\qquad
p_j-1\ge2^{h_j}(p_{j-1}-1).
\]

Since `h≤2^h−1` for every integer `h≥1`,

\[
\frac{h_j}{p_j-1}
\le\frac1{p_{j-1}-1}-\frac1{p_j-1}.
\]

Summing along the path, including its leaf, yields

\[
\sum_{j=0}^k\frac{h_j}{p_j-1}
\le\frac{h_\ell+1}{\ell-1}-\frac1{p_k-1}
<\frac{h_\ell+1}{\ell-1}.                           \tag{7}
\]

Every leaf has the exact form `ℓ=2^h5^w−1`. Distinct leaves have distinct pairs `(h,w)`, by uniqueness of the factorization of `ℓ+1`. If `w=0`, the label 1 is not prime, so `h≥2`. If `w≥1`, then `h≥1`. Summing over **all** such pairs only enlarges the leaf sum; no cutoff on actual leaves is introduced.

For the pure pairs,

\[
\begin{aligned}
\sum_{h\ge2}\frac{h+1}{2^h-2}
&\le\frac32+\frac43\sum_{h\ge3}\frac{h+1}{2^h}\\
&=\frac32+\frac43\cdot\frac54=\frac{19}{6}.
\end{aligned}
\]

For the charged pairs, `2^h5^w≥10`, and therefore

\[
\begin{aligned}
\sum_{h,w\ge1}\frac{h+1}{2^h5^w-2}
&\le\frac54
\left(\sum_{h\ge1}\frac{h+1}{2^h}\right)
\left(\sum_{w\ge1}5^{-w}\right)\\
&=\frac54\cdot3\cdot\frac14=\frac{15}{16}.
\end{aligned}
\]

Combining (6)–(7) proves

\[
\boxed{\quad
0\le\epsilon_F(2)
<2\left(\frac{19}{6}+\frac{15}{16}\right)
=\frac{197}{24}.
\quad}                                             \tag{8}
\]

This constant is deliberately elementary and is not claimed optimal. No primality enumeration is used: even composite leaf candidates in the enlarged grid are allowed in the upper bound.

## 4. Decay, curvature, and the integral version

Write `H_p=H(T_p)`. By (4) for a single subtree, `L_p(z)>H_p≥1`. Hence `F_p(z)/z^{H_p}` increases, and for `z≥2`,

\[
F_p(z)\ge(z/2)^{H_p}p\ge(z/2)p.
\]

Put `t=2/z∈(0,1]`. Then each ancestor factor satisfies `b_p(z)≤1+t/p`. Expanding a finite product with nonnegative coefficients gives

\[
\prod_{u\in\mathcal A_F(v)}(1+t/u)-1
\le t\left(\prod_{u\in\mathcal A_F(v)}(1+1/u)-1\right).
\]

Using (4),

\[
\boxed{\quad
0\le\epsilon_F(z)\le\frac2z\epsilon_F(2)
<\frac{197}{12z},\qquad z\ge2.
\quad}                                             \tag{9}
\]

The empty case has equality zero throughout. For `2≤x≤y`, integration gives the explicit bounded change of the normalized leading term:

\[
0\le
\log\frac{A_F(y)/y^{H_F}}{A_F(x)/x^{H_F}}
\le2\epsilon_F(2)\left(\frac1x-\frac1y\right).       \tag{10}
\]

Since `A_F(z)/(5^{W_F}z^{H_F})→1` as `z→∞`,

\[
\boxed{
\log\frac{5^{W_F}z^{H_F}}{A_F(z)}
=\int_z^\infty\epsilon_F(u)\frac{du}{u}
\le\frac2z\epsilon_F(2)<\frac{197}{12z}.}             \tag{11}
\]

There is an exact curvature sign as well. Using `x=log z`, differentiate the ancestor products:

\[
\frac{d\epsilon_F}{dx}
=-\sum_{v\in F}h_vB_v(z)
\sum_{u\in\mathcal A_F(v)}\frac{L_u(z)}{F_u(z)+1}<0  \tag{12}
\]

for a nonempty forest. Thus `log A_F(e^x)` is strictly concave: its first derivative is `H_F+ε_F(e^x)` and its second derivative is the negative quantity in (12). The same is true after subtracting its linear leading-degree term.

These are genuinely uniform regularity statements. They bound the normalized variation while leaving the linear degree term free.

## 5. Exact two-source definitions and the all-parity lower bound for Y

Let `D_2,D_5` be the disjoint complete forests supplied respectively by `2^a+1` and `5^e+1`. Put

\[
c=v_5(2^a+1),\quad
X=c+W(D_2),\quad Y=H(D_5).
\]

The actual source lifts are

\[
S_2(Z)=5^c A_{D_2}(Z),\qquad S_5(Z)=2A_{D_5}(Z).
\]

The source valuations and complete rows give

\[
S_2(2)=2^a+1,\qquad S_5(2)=5^e+1,
\]

and

\[
H(D_2)=a-Y,\quad W(D_5)=e-X,\quad
\deg S_2=a-Y,\quad\deg S_5=Y,
\]

\[
\operatorname{lc}S_2=5^X,\qquad
\operatorname{lc}S_5=2\cdot5^{e-X}.                  \tag{13}
\]

Cancellation at 2 also yields, with `F(D)=∏_{p∈D}(1+1/p)`,

\[
F(D_2)=\frac{5^X}{2^Y(1+2^{-a})},\qquad
F(D_5)=\frac{2^{Y+1}}{5^X(1+5^{-e})}.
\]

Since both forest abundances are at least 1,

\[
2^Y<5^X<2^{Y+1},\qquad Y=\lfloor X\log_2 5\rfloor. \tag{14}
\]

For clarity, the small-charge exclusion used here is reproduced rather than left as an unnamed extra hypothesis. If `e≥41` and `8∤e`, its three possible dyadic classes force these complete five-source trees:

| Class of `e` | Forced tree | Binary cost | Abundance |
|---|---|---:|---:|
| odd | `{3}` | 2 | `4/3` |
| `e≡2 mod 4` | `13→7` | 4 | `16/13` |
| `e≡4 mod 8` | `313→157→79` | 6 | `320/313` |

They come from the source divisors `5+1`, `5²+1`, and `5⁴+1`; the exponent quotient is odd in each applicable class.

For `X=1,2,3`, (14) gives `Y=2,4,6`, respectively. A forced tree whose cost exceeds `Y` is impossible. Equality of the cost with `Y` leaves no other ordinary vertex, so the complete five source must be exactly 6, 26, or 626, forcing `e=1,2,4`. If the cost is smaller, the remaining cases contradict the displayed abundance: for `X=2`, `F(D_5)<32/25<4/3`; for `X=3`, `F(D_5)<128/125<16/13<4/3`. Consequently

\[
\boxed{e\ge41,\quad8\nmid e,\quad(E)
\quad\Longrightarrow\quad X\ge4,\quad Y\ge9.}       \tag{15}
\]

This covers **both parities of e** and uses only conditions already included in H2. It is the elementary inherited argument in `Erdos1052/Reports/charge-two-20261204/PROOF.md`, Section 1; no new bound on an unknown forest parameter is assumed.

## 6. Exact multiplicity of Z−2 in each source discrepancy

Let `ε_2,ε_5` be (1) for `D_2,D_5`. Their sum is `ε_P` for the whole forest, and (8) applies to that sum as well as to each separately.

For the binary discrepancy `E_2(Z)=S_2(Z)−(Z^a+1)`, differentiation at 2 gives

\[
\frac{2E_2'(2)}{2^a+1}
=(a-Y)+\epsilon_2(2)-\frac{a2^a}{2^a+1}
=-Y+\epsilon_2(2)+\frac a{2^a+1}.                   \tag{16}
\]

For every positive integer `a`, `a/(2^a+1)≤1/2`. Combining this with (8) and (15),

\[
\frac{2E_2'(2)}{2^a+1}
<-9+\frac{197}{24}+\frac12=-\frac7{24}.
\]

This proves the first inequality in (2). Since `E_2(2)=0` and its derivative is nonzero, its multiplicity at 2 is exactly one.

For the five discrepancy `E_5(Z)=S_5(Z)−(5^e+1)`,

\[
\frac{2E_5'(2)}{5^e+1}=Y+\epsilon_5(2)>0.           \tag{17}
\]

Thus its multiplicity is also exactly one. In the stated H2 range this quantity exceeds 9. The five-source forest is nonempty since `v_2(5^e+1)=1` and `5^e+1>2`.

The inequalities rule out a higher-order lift at 2 for these particular source polynomials. They do not create such a lift or show that H2 requires one.

## 7. Source ratio monotonicity and integrated comparisons

For `z≥2`,

\[
\frac{d}{d\log z}\log\frac{S_2(z)}{z^a+1}
=-Y+\epsilon_2(z)+\frac a{z^a+1}< -\frac7{24}.       \tag{18}
\]

Therefore the binary source ratio strictly decreases after its value 1 at 2:

\[
\frac{S_2(z)}{z^a+1}< (z/2)^{-7/24}\quad(z>2).       \tag{19}
\]

The more precise integrated identity is

\[
\log\frac{S_2(z)}{z^a+1}
=-Y\log(z/2)+\int_2^z\epsilon_2(u)\frac{du}{u}
 +\log\frac{1+2^{-a}}{1+z^{-a}},                    \tag{20}
\]

with

\[
0\le\int_2^z\epsilon_2(u)\frac{du}{u}
\le\epsilon_2(2)(1-2/z).
\]

The five source has the companion identity

\[
\log\frac{S_5(z)}{5^e+1}
=Y\log(z/2)+\int_2^z\epsilon_5(u)\frac{du}{u}.       \tag{21}
\]

It is strictly increasing and is larger than `(z/2)^Y` for `z>2`. Differentiating (18) again with respect to `log z` gives

\[
\frac{d^2}{d(\log z)^2}\log\frac{S_2(z)}{z^a+1}
=\frac{d\epsilon_2}{d\log z}
-\frac{a^2z^a}{(z^a+1)^2}<0.                       \tag{22}
\]

The binary ratio's logarithm is thus strictly concave as well as strictly decreasing for `z≥2`. Its sign or curvature cannot supply an additional crossing on this interval.

## 8. Multiplying both source lifts: what cancels and what remains

Multiplying every complete row as a polynomial, with the true hub budgets, gives the exact identity

\[
S_2(Z)S_5(Z)\prod_{p\in P}(F_p(Z)+1)
=2\cdot5^eZ^a\prod_{p\in P}F_p(Z).                 \tag{23}
\]

This is a telescoping identity from the row recursion and `H(P)=a`, `W(P)+c=e`. It is not an identity after replacing `S_2` by `Z^a+1` and `S_5` by `5^e+1`.

Indeed put

\[
R(Z)=S_2(Z)S_5(Z)-(Z^a+1)(5^e+1).
\]

For `z≥2`, its corresponding ratio satisfies

\[
\frac{d}{d\log z}
\log\frac{S_2(z)S_5(z)}{(z^a+1)(5^e+1)}
=\epsilon_P(z)+\frac a{z^a+1}>0.                   \tag{24}
\]

This ratio has value 1 at 2. Thus `R` also has exactly a simple factor `Z−2`, with

\[
\frac{2R'(2)}{(2^a+1)(5^e+1)}
=\epsilon_P(2)+\frac a{2^a+1}>0.                   \tag{25}
\]

The sign assertion (25) requires only exact (E), not the H2 lower bound (15). It proves directly that the desired source replacements in (23) cannot hold as a polynomial identity. The full deformed balance difference is

\[
\begin{aligned}
&(Z^a+1)(5^e+1)\prod_p(F_p+1)
-2\cdot5^eZ^a\prod_pF_p\\
&\hspace{2em}=-R(Z)\prod_p(F_p(Z)+1),
\end{aligned}
\]

and its factor `Z−2` is simple as well, since every `F_p(2)+1` is positive.

The logarithm in (24) is strictly concave in `log z`, by (12) and the same negative correction as in (22). However, its total increase is finite. Taking the limit in (20)–(21) gives precisely

\[
\boxed{
\int_2^\infty\epsilon_P(u)\frac{du}{u}
=\log\frac{2}{(1+2^{-a})(1+5^{-e})}
=\log F(P).}                                      \tag{26}
\]

The degree terms `−Y log(z/2)` and `+Y log(z/2)` cancel. The remaining identity (26) is the original ordinary abundance, expressed as an integral of the normalized derivative. It is valuable for identifying the exact limitation: the integral removes the degree rather than bounding it.

## 9. Why this has not bounded a

The uniform derivative excess controls the normalized leading terms and proves that all the natural source discrepancies meet at 2 transversely. No step requires higher-order agreement, and (25) actually forbids it for the full balance deformation. Thus one cannot obtain extra powers of `Z−2` merely by multiplying more of the true rows.

The curvature signs and (19)–(21) fix the direction of each source's departure from its value at 2. They leave the unbounded linear terms `(a−Y)log z` and `Y log z` intact. After the sources are combined those terms sum to `a log z` and cancel the target's leading degree. Equation (26) consequently contains no growing degree obstruction.

At fixed transfer, the integral bounds also support compactness of normalized profiles away from the critical disk. But equality of a limiting normalized function at one rational point to a rational number does not prove that the limiting function is rational or is represented by a finite forest. Such an implication would require an additional theorem; it is not supplied by a bound on logarithmic derivatives, concavity, prime-core irreducibility, or pairwise coprimality alone.

Evaluation at an additional fixed integer `m≥3` does not close that gap by elementary integer spacing. Equation (11) places the rational normalized value `A_F(m)/(5^{W_F}m^{H_F})` in a fixed interval with endpoints independent of `H_F`. Its permitted denominator still grows like `m^{H_F}`. In unnormalized form the permitted interval consequently grows with the degree, rather than shrinking below one integer spacing. Even the decay bound `O(1/m)` leaves an error of order `5^{W_F}m^{H_F-1}`. No additional equation identifying `S_2(m)` with `m^a+1` or `S_5(m)` with `5^e+1` follows from the true source values at 2. This identifies the failure of that particular extra-evaluation attempt, not the impossibility of every argument using other evaluation points.

No upper bound for `a`, `e`, `X`, the number of vertices, or the degree of any prime core has been proved here. The all-branches H2 remains open. The positive output is the absolute derivative-excess bound (8), its decay and integral forms, and the exact simple-contact statements (16)–(25), all on genuine complete forests.

## 10. Source comparison and proof status

The definitions of `X,Y`, the two-source cancellation identities, and the all-parity `X≥4` exclusion are those in `Erdos1052/Reports/charge-two-20261204/PROOF.md`, Section 1; the relevant small-charge argument is fully reproduced in Section 5 above.

The all-branches specialized polynomial definition and prime-core results are recorded in `../all-branches-prime-polynomials-20261207/PROOF.md` (repository report path `Erdos1052/Reports/all-branches-prime-polynomials-20261207/PROOF.md`). Earlier derivative work in `Erdos1052/Reports/leaf-crt-global-derivative-20261205/PROOF.md` concerns a different marked deformation at evaluation 1 and derivative lattice conditions modulo source primes. It supplies related ancestor weights, but does not state the uniform fixed-point degree-excess bound (8). The current proof retains the actual binary row exponents in those weights and pays for them by (7).

The familiar selected-child path partition and telescoping path bounds are inherited techniques, not new methodology. The source-lift result is proved here by exact differentiation, positive products, and complete geometric sums. No numerical experiment, finite exponent exclusion, new external analytic theorem, or formal Lean acceptance is used as a substitute for the universal proof. This is a scoped repository comparison, not an exhaustive literature-priority assertion.
