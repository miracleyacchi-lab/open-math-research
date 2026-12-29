# A moving-coefficient refinement and a necessary large-valuation phenomenon

This proof strengthens the scope of [return.md](return.md). It uses the same auxiliary polynomial but a different recurrence argument in the last step. The bounded-$W$ theorem in [effective.md](effective.md) does not depend on this refinement.

## 1. Statement for products

Consider a finite nonempty collection of sequences of integers $q_j>1$ tending to infinity, with
$$
 q_{j+1}=1+(q_j^{e_j}-1)/2^{k_j},\qquad e_j\ge2,\qquad k_j\ge1
$$
where $e_j,k_j$ are integers. Set $L_j=\log_2 q_j$. Suppose on each sequence
$$
 k_j=o(e_j L_j).                                                      \tag{1}
$$
Then the product over all sequences and steps of
$$
 b_j=2^{k_j}q_{j+1}/q_j^{e_j}=1+(2^{k_j}-1)/q_j^{e_j}
$$
is transcendental. No restriction to powers of 2 is needed for this statement.

### Choice of time and the height inequality

We may delete finitely many initial blocks, multiplying by a nonzero rational. Fix $\beta=3/2$. Since $e_j L_j-k_j\le L_{j+1}\le e_j L_j$, we can arrange $L_{j+1}\ge\beta L_j$, $e_j L_j\le2L_{j+1}$ and $L_1\ge1$ on every sequence. Mark the completion of step $j$ at
$$
 t_{j+1}=\lfloor\log_\beta L_{j+1}\rfloor.
$$
The marks are separated by at least one time unit on each sequence. We have $0<b_j-1\le 2^{-L_{j+1}/2}$ after a finite deletion. A product of any subset of the blocks finishing after time $u$ differs from 1 by at most $2^{-c\beta^u}$ for all large $u$, with a constant $c>0$. The logarithm of the height of each block is $O(L_{j+1})$.

Suppose the full product $H$ is algebraic. At every sufficiently late integer $t$ let $X_i(t)$ be the current base $q_j$ with $t_j\le t<t_{j+1}$ on the $i$-th sequence, and $H_t$ the remaining product after all completions through $t$. As in Section 2 of [return.md](return.md), write $H_t=H U_t/V_t$ with $0<U_t\le V_t$ integers. Then
$$
 \log_2(V_t\prod_i X_i(t))=O(\beta^t).
$$
Here and below, for a rational $a/b$ in lowest terms its logarithmic height is $\log_2\max(1,|a|,|b|)$. For any fixed $D\ge1$ and polynomials $P_t$ in the current reciprocals and remaining product of degree $\le D$ in each variable, with rational coefficients of logarithmic heights $o(\beta^t)$, a nonzero value has magnitude at least
$$
 2^{-AD\beta^t-o(\beta^t)}                                           \tag{2}
$$
for a constant $A$ independent of $D$. The same holds along subsequences. Indeed multiply by the product of the coefficient denominators and by $(bV_t\prod_i X_i(t))^D$ with $bH$ integral. There are only a fixed number of coefficients for fixed $D$. Their heights and the logarithms of the upper bounds for all conjugate unscaled values contribute $o(\beta^t)$. Take the nonzero integer field norm as before. Applying (2) to $H_t-1$ shows that every sufficiently late interval of some fixed length contains a completion.

## 2. Records including the coefficients

Use the compact shift construction of Section 3 of [return.md](return.md), with the following changes. At each time $t$ record for each sequence the integer $e_j$ of the block completed there, with $0$ for no completion. Use the same compactified integer alphabet. Define
$$
 a_{i,t}=2^{k_j}\quad\text{if step }j\text{ is completed there},\qquad
 a_{i,t}=1\quad\text{otherwise}.
$$
At each time record all equality bits for rational polynomials in $X_i(t),H_t$ and **finitely many** variables from the countable family $a_{i,t+b}$, $b\in\mathbb Z$. Use arbitrary fixed values for undefined initial data. Negative-time padding is immaterial.

In an invariant limit of the averages, almost surely no exponent mark is infinite. Indeed a mark $e_j>R$ has preceding gap at least $\log_\beta(R/2)-1$ since $L_{j+1}/L_j\ge e_j/2$. The number of such marks up to $N$ is at most $1+N/(\log_\beta(R/2)-1)$ for large $R$. The same clopen-set argument as before applies. Almost surely the sets of completion times on active indices are unbounded in both directions, inactive ones have none, and at least one index is active.

Fix a record in the support which is realized by times $t_n\to\infty$. All arguments below will apply on a set of full measure simultaneously at every integer shift. Form the field $F$ of rational expressions in the symbols $a_{i,b}$ for all shifts $b$, modulo the recorded identities, allowing only nonzero denominators. More explicitly, quotient the polynomial ring over $\mathbb Q$ by its eventual-zero ideal along the realizing subsequence, and take fractions. The ideal is prime because the bits of each polynomial eventually stabilize. This is a countable field of characteristic zero. For every fixed expression its values at $t_n$ are eventually defined and have logarithmic height $o(\beta^{t_n})$. This follows from (1), $e_j L_j\le2L_{j+1}$, and the fixed finite set of shifts involved. Fields at different shifts of the record are identified by relabelling the indices of all $a$'s. This works because every equality of rational expressions can be tested after clearing denominators and the same actual coefficients occur under the matching shifts.

At a shift $b$ of the record let $I_b$ be the prime ideal of relations over $F$ in the active coordinates $x=(x_i)$ and the last coordinate $y$, tested on $(X_i(t_n+b),H_{t_n+b})$. Let $V_b$ be the integral affine variety defined by $I_b\cap F[x]$. For each active coordinate $i$ and fixed shift, $\log_2 X_i(t_n+b)\ge \eta_b\beta^{t_n+b}$ eventually for some $\eta_b>0$, by the finite distance to a preceding mark. This implies that coordinate is transcendental over $F$. A nonzero univariate polynomial of fixed degree over $F$ has coefficients of sublinear logarithmic height on this scale, so the usual root bound makes the logarithms of all its specialized roots $o(\beta^{t_n+b})$.

## 3. Interpolation over $F$

The class of $y$ is algebraic over $F(V_b)$ at each shift. We give details to justify varying the coefficients. Use $t=t_n+b$, reciprocals $z$ of the current active variables, and the dimensions $r(D)$ of their monomials of total degree at most $D$ modulo their relations, now over $F$. As in Section 4 of [return.md](return.md), $r(LD)\le(mL+1)^m r(D)$ for $m$ active indices. Choose $L,D$ with $\eta_b L>A+1$ and $D+1>(mL+1)^m$, and $J$ with $c\beta^J>(A+1)D$. At this shift take the next $J$ time units. For large $n$ the exponent marks are fixed and the coefficients of all steps in the window are elements of $F$.

In terms of the reciprocals, each step has map and factor
$$
 z\longmapsto \frac{a z^e}{1+(a-1)z^e},\qquad 1+(a-1)z^e .
$$
Let $G(z)$ be the finite product using those maps. Use the same basis of $r(D)$ monomials and powers $0,\ldots,D$ of $y$ to choose a polynomial $P(z,y)$ over $F$, nonzero as a polynomial in $y$ modulo the relations of $z$, such that the Taylor polynomial of $P(z,G(z))$ through degree $LD$ lies in those relations. The number of linear conditions is at most $r(LD)$. Its Taylor polynomial vanishes exactly at the specialized current reciprocals for large $n$.

For clarity about uniformity, represent $P(z,G(z))$ as a rational function with denominator of constant term 1. After subtracting the Taylor polynomial the numerator has only terms of degree at least $LD+1$. All coefficients in this fixed finite expression have absolute value at most $2^{o(\beta^t)}$ at specialization, and the denominator tends to 1. Thus the remainder has magnitude at most $2^{-\eta_b(LD+1)\beta^t+o(\beta^t)}$. Replacing the finite-window product by $H_t$ changes the polynomial value by at most $2^{-c\beta^{t+J}+o(\beta^t)}$ using the remaining tail and the fixed degree. By (2) the specialized $P(z,H_t)$ is eventually zero. This proves the assertion.

## 4. The two integer quantities that recur

Let $\delta_b$ denote the degree of the monic minimum polynomial of $y$ over $F(V_b)$ and let $C_b$ be its nonzero constant coefficient. Define $U(x)=\prod x_i$ over active indices and $D_b=C_b U^{\delta_b}$. Choose a polynomial numerator $A_b$ of $D_b$ which is nonzero on $V_b$. Let $N_b$ be the number of minimal primes of the ideal of $V_b$ plus $(A_b)$ in $F[x]$. This is finite by Noetherianity.

The choices and the integer pair $(\delta_b,N_b)$ can be made measurably and equivariantly by using a fixed enumeration of finite strings of rational expressions with shifts relative to the observation time. Take the least possible degree and then the first valid coefficient representation, including a representation of the numerator. All identity and denominator tests are bits after clearing denominators. For $N_b$, every ideal of the finite-variable polynomial ring over the countable field $F$ has a finite list of generators. Thus membership, primality, inclusion, equality, minimality, and the existence of at least $k$ distinct minimal primes are countable Boolean combinations of such tests. This also explains why the entire ideal of relations in the countably infinite collection of $a$'s need not recur.

Almost surely $(\delta_b,N_b)$ returns to its value at $0$ infinitely often for $b>0$, by the countable-class recurrence argument in [return.md](return.md). Choose such a record satisfying the preceding almost-sure conditions.

## 5. Passing zeros between different varieties

Let $G_b:V_b\to V_{b+1}$ act on a coordinate with a completion at $b+1$ by $x\mapsto 1+(x^e-1)/a$ and on all other active coordinates by the identity. This is finite and onto, since substitution pulls back precisely the true relations, and each coordinate is integral over the image. Inactive coordinates have no completions in the indicated fixed interval at sufficiently late realizing times. Let $B_b$ be the reciprocal of the product of the completed factors, so $y$ at shift $b+1$ specializes to $B_b(x)y$ at shift $b$. It follows by pulling back minimum polynomials that $\delta_b\le\delta_{b+1}$. By recurrence this is constant for $b\ge0$, say $d$. Uniqueness of monic minimum polynomials now gives
$$
 C_{b+1}\circ G_b=C_b B_b^d,\qquad
 D_{b+1}\circ G_b=D_b P_b,\qquad
 P_b=\prod_{i\text{ completing at } b+1}(x_i^{e_i-1}/a_i)^d .
$$
Here $P_b$ is a nonzero regular function. The subscripts on its factors use the actual completion at that shift.

Normalize the $V_b$ over $F$. Exactly as in [divisor.md](divisor.md), there are finite surjective maps $g_b$ between these normalizations, and the order at each prime divisor $E$ satisfies
$$
 e_E\,\operatorname{ord}_{g_b(E)}D_{b+1}
  =\operatorname{ord}_{E}D_b+\operatorname{ord}_{E}P_b,\qquad e_E\ge1.
$$
Fix an active coordinate $i$. Consider times $b\ge0$ just before it changes. At all but finitely many such times the following two facts hold.

1. The fiber $x_i=0$ on the affine normalization at $b$ is nonempty. Otherwise all geometric preimages of 0 under the composition of the first $b$ coordinate maps would be missing from the projection at time 0. These finite nonempty sets for different such times are disjoint. Indeed any intervening composition containing a change sends 0 to a nonzero element. This is tested by specialization, since every changing map is strictly increasing on $[0,1)$ and takes it into $(0,1)$. The projection at 0 has cofinite image on geometric points by dominance and constructibility.
2. No prime divisor over that fiber is a pole of $D_b$. A pole there would pull back to a pole divisor of $D_0$ by the order equality and lying over. For distinct such times one pole divisor at time 0 cannot serve twice, by the same nonzero composition argument. There are only finitely many poles of $D_0$.

For every such good time choose a prime divisor over $x_i=0$, using the principal ideal theorem. The order equality gives a zero of $D_{b+1}$ along its image because $P_b$ vanishes there. This zero propagates forward. At a later time $T$ the propagated divisors lie over **distinct** values of $x_i$ for all good $b<T$. To see this, specialize the finite strings of maps. A trajectory started at 0 at the earlier time is strictly positive when the later one starts at 0, and subsequent maps are strictly increasing. The strict inequalities at all large specializations rule out equality in $F$.

Each such zero divisor maps to a codimension-one irreducible subset of $V_T$ where $A_T$ vanishes. Because $A_T$ is nonzero on $V_T$, the subset defines a minimal prime over its principal ideal in the coordinate ring. Distinct fiber values give different minimal primes. Thus $N_T$ tends to infinity, contradicting the returns to $N_0$. This proves the theorem. $\square$

## 6. Consequence for bounded $D$

**Proposition.** Suppose there are infinitely many distinct unitary perfect numbers with $D\le A$ for a fixed $A$. There exist a real $\epsilon>0$, a fixed exponent $e\ge2$ which is a power of 2, and an infinite set of primes $q$ satisfying
$$
 2^{v_2(q+1)}\ge q^\epsilon,\qquad (q^e+1)/2\text{ is prime},\qquad
 q\equiv7\pmod8.                                                   \tag{4}
$$
Every finite subset of these primes occurs **simultaneously**, with that same exponent $e$ on each, in infinitely many of the solutions. In fact the primes can all be taken from one limiting path, and their missing supply can all be taken from the same nonfree row in each solution, as specified below.

To prove this, use the cycle classification and [the compactness argument](rays.md), Sections 1 through 3 only, with at most $A+1$ paths and cycles. No $B_h$ assumption is needed for these steps. In the stabilized set at least one infinite path exists. List the repeated bases along each infinite path. The recursions, with $L_j=\log_2 q_j$, $t_j=v_2(q_j-1)$ and $h_j=v_2(q_j+1)$, give
$$
 t_{j+1}=t_j+h_j+\log_2 e_j-1-k_j,\qquad
 L_{j+1}\ge e_j L_j-k_j .
$$
All $e_j$ are powers of 2. Suppose $h_j=o(e_jL_j)$ along each path. The quantity $a_j=t_j+h_j+\log_2e_j-1$ is at most $\log_2(q_j^{e_j}-1)<e_j L_j$ by factorization. Thus
$$
 \frac{t_{j+1}}{L_{j+1}}
 \le \frac{a_j-k_j}{e_j L_j-k_j}
 \le \frac{a_j}{e_j L_j}
 \le \frac12\frac{t_j}{L_j}+o(1).
$$
Distinctness gives $L_j\to\infty$, and $\log_2e_j/e_j$ is bounded. Taking the limsup shows $t_j/L_j\to0$. Then $k_j\le a_j=o(e_j L_j)$. By the theorem the product on the infinite paths after finite deletions would be transcendental, whereas the full stable product is 2 and the removed factor rational.

Consequently on at least one path $h_j\ge c e_j L_j$ infinitely often for some $c>0$. Since $h_j\le L_j+1$, the exponents on that subsequence are bounded. Take a further subsequence with a single exponent $e$ and discard finitely many terms to get (4). Simultaneous occurrence follows from stabilization.

Every such $q$ fails to divide $2^a+1$ because 2 has odd order modulo $q$. At most one copy can come from free rows, by injectivity. Hence at least one nonfree row $z^g$ supplies it, with $q\mid z^g+1$. The exponent $g$ must be odd since $q\equiv3\pmod4$. Order the nonfree rows of every solution by their values, and label each stable $q$ by the first index that supplies it. Diagonal selection makes each index eventually fixed, since there are at most $A$ choices. An infinite subset has the same index. This need not mean that the numerical value of the row is fixed across solutions. For a finite subset $S$ of this infinite set, the selected row satisfies
$$
 z^g+1\ge 2\prod_{q\in S}q
$$
in all sufficiently late solutions along the subsequence. This last condition by itself does not lead to a contradiction.

**Effective form.** For example, fix integers $A,B\ge0$ and a computable nonnegative integer function $b(q,e)$ with $b(q,e)/(e\log_2q)\to0$ uniformly for $e\ge2$ as $q\to\infty$. The number of solutions with $D\le A$ and at most $B$ repeated bases failing $v_2(q+1)\le b(q,e_q)$ is effectively finite. In [effective.md](effective.md) replace the first test with this count. The same stabilization gives the small-$h_j$ condition after finite deletions, and the proof above applies. A concrete example is $b(q,e)=\lfloor e\sqrt{\lfloor\log_2 q\rfloor}\rfloor$. The condition need only be tested on repeated bases whose row is free. This does not bound $D$ or exclude the large-valuation alternative (4) in general.
