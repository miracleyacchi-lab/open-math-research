# Transcendence for finitely many varying polynomial recursions

Use [the affine divisor lemma](divisor.md). This proof does not require the separate quadratic result in [mahler.md](mahler.md). Recurrence below refers to equality of polynomial **relations**. No exponent sequence has to be periodic.

## 1. Statement

Let $s\ge1$ be finite. In each of $s$ sequences suppress the first index and write
$$
 q_{j+1}=f_{e_j,k_j}(q_j)=1+\frac{q_j^{e_j}-1}{2^{k_j}},
 \qquad e_j=2^{d_j},\qquad m_j=\sum_{\nu<j}d_\nu,\qquad j\ge1.
$$
Assume that $q_j>1,d_j\ge1,k_j\ge1$ are integers, and for positive constants $c,C$ common to the finitely many sequences,
$$
 \log_2 q_j\ge c\,2^{m_j},
 \qquad
 \sum_{\nu<j}k_\nu\le C(1+m_j).                                      \tag{1}
$$
Then the following number is transcendental:
$$
 H=\prod_{i=1}^s\prod_{j\ge1} b_{ij},\qquad
 b_j=\frac{2^{k_j}q_{j+1}}{q_j^{e_j}}
     =1+\frac{2^{k_j}-1}{q_j^{e_j}}.                                \tag{2}
$$
Neither primality nor disjointness is required. Individual $d_j$ and $k_j$ can be unbounded. For Erdős #1052 only irrationality will be needed.

## 2. Integer cuts and heights

Increase $C$ if necessary. Since $q_{j+1}\le q_j^{e_j}$, also $\log_2 q_j\le C2^{m_j}$. Say block $j$ is completed at integer time $m_{j+1}$. Then
$$
 0<b_j-1\le 2^{C(1+m_{j+1})-c2^{m_{j+1}}}.
$$
At most $s$ blocks finish at any one time. The product converges, and there is $c_1>0$ such that a product of any selection of blocks finishing after time $u$ differs from $1$ by at most $2^{-c_1 2^u}$ for all sufficiently large integers $u$. Indeed one sums the last estimate over completion times, absorbing the linear term by half the negative exponential and then summing a geometrically decreasing tail.

At $t\ge0$ let $j_i(t)$ be the unique $j$ on sequence $i$ with $m_j\le t<m_{j+1}$. Put
$$
 X_i(t)=q_{i,j_i(t)},\qquad H_t=H\bigg/\prod_{i,j:\,m_{i,j+1}\le t} b_{ij}.
$$
We remove **only completed blocks**. In particular $H_t>1$ and $H_t\to1$.

Assume $H$ algebraic. We record a height estimate uniform in degree. For any fixed integer polynomial $P(z_1,\ldots,z_s,y)$ of degree at most $D\ge1$ in each variable, and some $A>0$ independent of $P,D,t$,
$$
 P(1/X(t),H_t)\ne0\quad\Longrightarrow\quad
 |P(1/X(t),H_t)|\ \ge c_P\,2^{-AD2^t},\qquad c_P>0.               \tag{3}
$$
The reciprocals are coordinatewise. To see this, write $H_t=H U_t/V_t$ with $0<U_t\le V_t$ positive integers. We can take $V_t$ to be the product of $2^{k_j}q_{j+1}\le 2q_j^{e_j}$ over completed blocks. Thus $\log_2(V_t\prod_i X_i(t))=O(2^t)$ by the upper bound on $q_j$ and summation over distinct completion times per sequence. Take an integer $b>0$ with $bH$ integral over $\mathbb Z$. Multiplication of the polynomial value by $(bV_t\prod_i X_i(t))^D$ gives an algebraic integer. The other conjugates of the unscaled value are bounded in terms of $P,H$ because $U_t/V_t\le1$ and the reciprocals are bounded. Its scaled nonzero field norm in $\mathbb Q(H)$ has magnitude at least one. This proves (3). For rational $H$ simple clearing of denominators suffices.

Applying (3) to $y-1$ and choosing an integer $l$ with $c_1 2^l>A$ shows that every sufficiently late interval $(t,t+l]$ contains a completion.

## 3. Finding a recurrent collection of exact relations

Very large changes of exponents could invalidate a finite-alphabet argument. Use the following data at every integer time $t\ge0$.

1. For each sequence record $0$ if no block finishes at $t$, and the positive integer $k_j$ if block $j$ finishes there. The alphabet is $\mathbb N_0\cup\{\infty\}$ with the one-point compactification topology. Finite symbols are isolated.
2. For each polynomial $P\in\mathbb Q[x_1,\ldots,x_s,y]$ record one bit specifying whether $P(X(t),H_t)=0$. The ring is countable.

Fill negative times arbitrarily. The space of two-sided records is compact metrizable, as a countable product of compact metrizable spaces. Write $S$ for the left shift, $w$ for the actual record. Take a weak subsequential limit $\mu$ of
$$
 N^{-1}\sum_{t=1}^N\delta_{S^t w}.
$$
Here only compactness of probability measures on a compact metric space is used. Equivalently take a diagonal subsequence on a countable algebra of clopen cylinders generating the topology. The resulting finitely additive probability extends to a measure, since a clopen set partitioned into clopen sets has a finite subcover by compactness. The measure is shift-invariant by telescoping on cylinders. Almost every record is a limit of $S^{t_n}w$ with $t_n\to\infty$, by taking the intersection of the closed orbit tails, each of measure one.

Almost surely no mark is $\infty$. In fact the number of marks $>R$ in times $1,\ldots,N$ in each sequence is at most $C(1+N)/R$ by (1), counting only completed blocks. This gives a bound $C/R$ for the measure of the clopen event at the origin, and then shift invariance and a countable union suffice. Almost surely each sequence either has no marks other than $0$, or has positive marks unbounded in both time directions. For example the events that a specified integer is its last positive mark are disjoint and have the same measure, hence measure zero. Call the latter, doubly unbounded sequences active. They form a nonempty shift-invariant set of indices at almost every record, by the fixed interval bound of Section 2.

At each such record restrict the equality bits at the origin to rational polynomials in the active coordinates and $y$. They define a prime ideal $I$ since along any realizing subsequence every individual equality or inequality eventually holds as recorded. In particular for a product equal to zero both factors cannot have their inequality bits set. There are only countably many possible ideals by the Hilbert basis theorem and countability of the coefficient field. The classes specified by the active set and the ideal are measurable by the countably many bits. Almost every record returns at arbitrarily large positive times to its own class. Indeed in each class the subset with no later visit has pairwise disjoint forward translates, hence measure zero. Points with a last later visit belong to countably many inverse shifts of such null sets. Use the countable union over classes.

Fix one such record, its $m\ge1$ active indices (relabelled $1,\ldots,m$), and realizing times $t_n\to\infty$.

- Each active sequence has a last completion at or before the origin a fixed finite distance in the past, and a next completion a fixed finite distance in the future. Every fixed finite time window of its marks is eventually identical along $t_n$. Consecutive positive marks are separated by $d_j$ units of time. Thus the parameters of the blocks completed in any fixed forward window are eventually fixed.
- With $x(n)=(X_1(t_n),\ldots,X_m(t_n))$ and $y(n)=H_{t_n}$, there is $\eta>0$ such that $\min_i\log_2 x_i(n)\ge\eta 2^{t_n}$ eventually. This follows from the fixed distances to the last completions and (1). Each coordinate $x_i$ is therefore transcendental over $\mathbb Q$ in the fraction field defined by $I$.
- Inactive sequences have no completions within any fixed distance in the future for sufficiently large $n$. Their factors in $y(n)$ can therefore be approximated by 1 to precision $2^{-B2^{t_n}}$ for any fixed $B>0$ by Section 2.
- There is a fixed positive return time $T$ with the same active set and ideal, long enough to include at least one completion on every active sequence in $(0,T]$. Neither the other marks nor the inactive coordinates need recur.

## 4. Algebraicity of the remaining product over the active coordinates in the record

Write $z_i(n)=1/x_i(n)$. Let $I_z$ consist of polynomials in $\mathbb Q[z_1,\ldots,z_m]$ vanishing eventually on $z(n)$. This is exactly the ideal obtained by testing the corresponding numerators in $x$ using the bits. Let $r(D)$ be the dimension over $\mathbb Q$ of the images of polynomials of **total** degree $\le D$ modulo $I_z$. For a positive integer $L$,
$$
 r(LD)\le (mL+1)^m r(D)\qquad(D\ge m).                              \tag{4}
$$
Indeed write each exponent as a multiple of $\lfloor D/m\rfloor+1$ plus a remainder. The monomial from the remainders has total degree at most $D$. The possible vectors of multiples number at most $(mL+1)^m$. This argument avoids any independence assumption on the active coordinates.

Fix $L$ with $\eta L>A+1$, then $D\ge m$ so large that $D+1>(mL+1)^m$. Put $M=LD$. Choose a basis of $r(D)$ monomials of degree $\le D$ and let $P(z,y)$ be a linear combination of those monomials times $y^b$, $0\le b\le D$.

Choose a fixed forward window $(0,J]$ with $c_1 2^J>(A+1)D$. For the active blocks completed in this window express their contribution as a function $F(z)$ of the starting reciprocals using, successively,
$$
 z\longmapsto\frac{2^k z^e}{1+(2^k-1)z^e},\qquad
 b=1+(2^k-1)z^e .
$$
This is a fixed rational function regular at the origin with rational Taylor coefficients. Its evaluation at $z(n)$ uses exactly the actual completed blocks in this window for all large $n$. Therefore
$$
 |y(n)-F(z(n))|\le 2\cdot 2^{-c_1 2^{t_n+J}}
$$
for all sufficiently large $n$, since $F(z(n))\le H_{t_n}\to1$.

Require the Taylor polynomial of $P(z,F(z))$ through degree $M$ to lie in $I_z$. There are at most $r(M)$ linear conditions over $\mathbb Q$, fewer than $(D+1)r(D)$ by (4). Choose a nonzero solution and clear denominators. At least one coefficient in $y$ survives modulo $I_z$ by the choice of basis. The Taylor polynomial vanishes **exactly** at $z(n)$ for large $n$. The Taylor remainder and the fixed polynomial's sensitivity to the last argument give
$$
 |P(z(n),y(n))|\ll 2^{-\eta(M+1)2^{t_n}}+2^{-c_1 2^{t_n+J}} .
$$
Both terms are smaller than the lower bound (3) by factors tending to zero. Hence the value is eventually zero. Clearing reciprocal variables gives a relation in $I$ that is not identically zero as a polynomial in $y$ over the field
$$
 F_0=\operatorname{Frac}\big(\mathbb Q[x_1,\ldots,x_m]/(I\cap\mathbb Q[x_1,\ldots,x_m])\big).
$$
This proves the asserted algebraicity. It concerns exact identities along the realizing subsequence. The numerical limit $H_t\to1$ alone would not yield it.

## 5. Returning to the same ideal contradicts the divisor lemma

Let $V$ be the affine irreducible variety over $\mathbb Q$ with coordinate ring in the last display. In the fraction field defined by $I$, let $R(y)$ be the monic minimum polynomial of the last coordinate over $F_0=\mathbb Q(V)$, with degree $d\ge1$ and nonzero constant term $C_0$. The last coordinate is nonzero because each $y(n)>1$.

Over the return interval $(0,T]$, let $G_i$ be the composition of the indicated maps $f_{e,k}$ in chronological order. Let $B_0(x)$ be the reciprocal of the product of the completed blocks, as in [the divisor lemma](divisor.md). There are no completions of inactive sequences in this fixed interval for sufficiently large $n$. Thus the new tuple is exactly
$$
 (G(x(n)),\,B_0(x(n))y(n)).
$$
Every denominator in $B_0$ is nonzero as a function on $V$ since each coordinate is transcendental and each univariate factor is nonzero. Returning to the identical ideal implies that a polynomial in $x$ vanishes on $V$ if and only if its substitution by $G$ vanishes on $V$. Consequently $G$ induces an injective endomorphism of the coordinate ring and maps $V$ onto $V$ by finiteness. It acts injectively on $F_0$. The equality bits also transfer any polynomial relation in the full tuple, clearing denominators first.

Replacing the coefficients of $R$ by their compositions with $G$, replacing $y$ by $B_0 y$, and dividing by $B_0^d$ therefore gives a monic relation of degree $d$ over $F_0$ for the original last coordinate. By uniqueness of the minimum polynomial its constant term is unchanged. Hence
$$
 C_0\circ G=C_0\,B_0^d.
$$
This is exactly the impossible identity of [divisor.md](divisor.md), since there is an active coordinate with at least one completed block and $e\ge2$. This contradiction proves transcendence. $\square$

## Background

The proof uses elementary recurrence for a stationary probability on a compact space of records, the [Hilbert basis theorem](https://stacks.math.columbia.edu/tag/00FM), and the algebraic facts listed in [divisor.md](divisor.md). The auxiliary polynomial argument is inspired by Mahler's method. It imposes no periodicity on the integer recursions. This is a paper argument and has not been formally verified.
