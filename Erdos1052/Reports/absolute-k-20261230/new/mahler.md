# A product along finitely many quadratic orbits

**Proposition.** Let $m\ge1$, let $f(x)=(x^2+1)/2$, and take odd integers $q_i\ge3$ for $1\le i\le m$. Suppose the forward orbits $\{f^{\circ k}(q_i) : k\ge0\}$ are pairwise disjoint. Then the positive real number

$$
 H=\prod_{i=1}^m\prod_{k\ge0}\bigl(1+f^{\circ k}(q_i)^{-2}\bigr)
$$

is transcendental. The entries need not be prime.

The external input is the classification of periodic subvarieties of a split polynomial map and its description of commuting polynomials. We use the statements in D. Ghioca and K. D. Nguyen, [*Dynamical anomalous subvarieties: structure and bounded height theorems*](https://arxiv.org/pdf/1408.5455), Theorem 2.3 and Proposition 2.4(d). The proof of the product assertion below uses an auxiliary polynomial.

## 1. Density of the simultaneous iterates

Write $x_{i,n}=f^{\circ n}(q_i)$, $X_n=(x_{1,n},\ldots,x_{m,n})$, and $\Phi=(f,\ldots,f)$ acting coordinatewise. All $x_{i,n}$ are odd integers. We have
$$
 2(q_i/2)^{2^n}\le x_{i,n}\le q_i^{2^n},
$$
by induction. This proves convergence of the product.

Every tail of $(X_n)$ is Zariski dense in $(\mathbf P^1)^m$ over $\overline{\mathbf Q}$. Indeed $f$ is disintegrated in the terminology of the cited theorem, since its finite critical point $0$ has an infinite orbit strictly increasing towards $1$, whereas the monomial and signed Chebyshev polynomials have only finite critical orbits. The only linear polynomial commuting with an iterate $g=f^{\circ k}$ for $k\ge1$ is the identity. For $N=2^k$, the coefficients of $x^N,x^{N-1},x^{N-2}$ in $g$ are respectively positive, zero, positive. Comparing these terms in $g(ax+b)=ag(x)+b$ gives $a^{N-1}=1$, $b=0$, then $a^{N-2}=a$, hence $a=1$. As $f$ itself is of minimum degree $\ge2$ among polynomials commuting with an iterate, Proposition 2.4(d) shows that the nonconstant commuting polynomials are precisely the iterates of $f$, including the identity.

The Zariski closures of the successive tails stabilize by Noetherianity. Their stable value $V$ satisfies $\Phi(V)=V$ because $\Phi$ is a closed morphism on the projective product. Its finitely many irreducible components are permuted by $\Phi$. Indeed each component must be the image of a component by irreducibility and surjectivity, which accounts for all images. Each component contains some point of the tail by density in $V$. If such a component were proper, Theorem 2.3 would impose either a periodic coordinate or a relation $x_j=f^{\circ k}(x_i)$ for distinct $i,j$. Both are impossible by growth and disjointness. This proves the claim.

## 2. An auxiliary polynomial on the tails

Define $T(z)=2z^2/(1+z^2)$ and
$$
 G(z_1,\ldots,z_m)=\prod_{i=1}^m\prod_{k\ge0}\bigl(1+(T^{\circ k}(z_i))^2\bigr).
$$
This defines an analytic function near $0$ with rational Taylor coefficients. For $|z|\le1/4$ the estimate $|T(z)|\le(8/15)|z|$ gives uniform convergence there, and each coefficient stabilizes in finite products since $T^{\circ k}$ has order $2^k$ at zero. Put $Z_n=(1/x_{1,n},\ldots,1/x_{m,n})$ and $H_n=\prod_{i=1}^m\prod_{k\ge n}(1+x_{i,k}^{-2})$. Then $G(Z_n)=H_n$ for large $n$, and
$$
 H_n=H A_n/B_n,\quad A_n=\prod_{i,k<n} x_{i,k}^2,\quad B_n=\prod_{i,k<n}(x_{i,k}^2+1),
$$
where $i$ always ranges from $1$ to $m$.

Suppose $H$ is algebraic, of degree $s$. For an integer $D$ large enough, put $M=\lfloor D^{1+1/m}/2\rfloor$. There exists a nonzero integer polynomial $P(z_1,\ldots,z_m,y)$ of degree at most $D$ in each variable such that $P(z,G(z))$ vanishes to order at least $M$ at $0$. Indeed this imposes at most $M^m<(D+1)^{m+1}$ rational homogeneous linear equations. It follows that
$$
 |P(Z_n,H_n)|\le C_D\exp(-c M2^n),\qquad c=\min_i\log(q_i/2)>0
$$
for all sufficiently large $n$. Here and below the constants indexed by $D$ may depend on the chosen polynomial.

To see the opposite bound at nonzero values, fix a positive integer $b$ such that $bH$ is an algebraic integer. Then $U_n=(bB_n\prod_i x_{i,n})^D P(Z_n,H_n)$ is an algebraic integer in $\mathbf Q(H)$. By the growth estimate and $0<A_n/B_n\le1$, all conjugates of $P(Z_n,H_n)$ have absolute value bounded by a constant $C'_D$ independent of $n$, and $\log(bB_n\prod_i x_{i,n})\le C2^n$ with $C$ independent of $D,n$. The absolute field norm of a nonzero $U_n$ is at least $1$, whence
$$
 |P(Z_n,H_n)|\ge (C'_D)^{1-s}\exp(-s C D2^n).
$$
Choose $D$ with $c M>s CD$. It follows that $P(Z_n,H_n)=0$ for every sufficiently large $n$.

## 3. No such algebraic relation exists

Work over $L=\overline{\mathbf Q}(x_1,\ldots,x_m)$. Call $R\in L[y]$ a relation if $R(X_n,H_n)=0$ for all sufficiently large $n$ outside some proper algebraic subset of the $X$-space containing all poles of its coefficients. This convention allows coefficients to be divided by a nonzero rational function. Relations form an ideal, and by density it contains no nonzero constant in $L$. The polynomial $P(1/x_1,\ldots,1/x_m,y)$ supplies a nonzero relation. Take the monic one of least degree $d\ge1$, which is unique by subtraction. Its constant term $C_0(x)$ is nonzero since $H_n>0$.

Write $B(x)=\prod_i x_i^2/(x_i^2+1)$. Since $H_{n+1}=B(X_n)H_n$, the polynomial $B(x)^{-d}R(\Phi(x),B(x)y)$ is another monic relation of degree $d$ if $R$ is the chosen one. The inverse image of a proper exceptional set is proper by dominance of $\Phi$. Uniqueness at the constant coefficient gives
$$
 C_0(\Phi(x))=B(x)^d C_0(x).
$$
Let $v(t)$ denote the order of $C_0$ at $x_1=t$ over $\overline{\mathbf Q}(x_2,\ldots,x_m)$. Only finitely many $t\in\overline{\mathbf Q}$ have nonzero order. With $\mathrm i^2=-1$, comparison gives
$$
 e_t v(f(t))-v(t)=d\bigl(2\mathbf 1_{t=0}-\mathbf 1_{t=\mathrm i}-\mathbf 1_{t=-\mathrm i}\bigr),
 \qquad e_0=2,\quad e_t=1\ (t\ne0).
$$
Substitution in the other variables preserves nonzero coefficients by dominance. Along the infinite forward orbit of $1/2$ the order is constant, hence zero. The equation at $0$ yields $v(0)=-2d$, and the one at $\mathrm i$ yields $v(\mathrm i)=-d$. Every proper iterated preimage of $\mathrm i$ avoids $0,\pm\mathrm i$ since none of these maps to $\mathrm i$ in positive time. All those preimages have order $-d$ and there are infinitely many since $\mathrm i$ is not periodic. This contradicts finite support and proves the proposition.

**Scope for Erdős #1052.** The proposition rules out any limiting abundance product equal to $2$ that consists of a nonzero rational prefactor and a positive finite number of disjoint full tails of the displayed form. It does not assert that every limiting product has that form. In particular, allowing infinitely many changes of the map or of the exponents requires a separate argument.
