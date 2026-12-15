# A split scalar reserve through the second-width seam

**M+C.** In strict rectangular H3, if
$$
                  a\ge7,\qquad b\ge350,\qquad E\le 2b,
$$
the generic critical tangent sum fills the ambient space. There is no restriction on a residue, on the sign of the canonical budget or on the supporting rank. The only new finite linear algebra is one constant $7\times6$ auxiliary construction over the rationals, with exact modular replay, not a sample of dimensions or contact planes.

Notation $L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ f=E-L,\ Q=E/L$, over $\mathbb C$. Inputs under Friedland/Workstreams/RECT-H3 at 3036d9ffe739d6f428cc646b8c8020516dc39e04: the archived short and diagonal cases, the $f\le9$ and AXIS_SUM closures, and SHARED_SPINE. The only use of the generic full-record test in FOLDED_CROSSES is the incidence and scalar argument of §§3–4, not the realization or slot hypothesis of §§1–2. The realization below is independent.

## 1. What must be realized

Assume $c>L$, $f>0$, $1<Q\le2$. Put $D=c-L,\ U=L/D$. Choose $k\le a$ selected pair products $e_i\otimes y_i$ and complete each list to a basis of the respective factors $X,Y$. Denote by $\mathcal D$ the union of their tangent domains, meaning the **sum**, modulo those $k$ radial lines. Its basis cells are in the first $k$ rows or first $k$ columns except the selected diagonals. The $i$th domain $\mathcal D_i$ consists of row $i$ and column $i$ except that diagonal. Every crossed cell $(i,j)$, $i\ne j\le k$, is one joint variable in both domains.

We seek dominance onto linear maps $\mathcal D\to V$, $\dim V=E$, of the actual radial quotient by $r$ independent products including the $k$ marks, allowing postcomposition by $\mathrm{GL}(V)$ and precomposition by any automorphism of $\mathcal D$ preserving every $\mathcal D_i$ and fixing the crossed cells pointwise. It suffices that the realized records be dense. Indeed this is the same dominance argument as in FOLDED_CROSSES §2.3 on the irreducible open of independent products and independent lists of selected marks. In §3 there the incidence in the small case asks for preimages that are independent **in the joint domain**, and in the large case asks for annihilation of the domain images; both tests are invariant under this entire group. The proof of independence uses geometric velocities in the genuine family **before** making any such change of coordinates.

Consequently once this dominance holds, it suffices to have $b>2k-2$, $c>W_0=a+k-3$ and
$$
 k>\frac{b-k+1}{b-2k+2}
       \left(C_0+\frac{(Q-1)W_0}{c-W_0}\right),\qquad
 C_0=Q+\frac{Q(1+U)}{Q-1}.                                  \tag{1}
$$
For clarity, the contact inequalities used here are
$(c-w)H\le(r-w)m-\nu-\sigma$ and $(c-w)g\ge (Q-1)Dw$, for $p_Z=E-H,\ g=p_Z-w,\ u=m+j=L-w$. They give $Hp_Z/(mg)\le C_0$ because $Q\le2$. For $u\le b-k$ the independent lift test gives $kug\le Hp_Z$; otherwise $k(u-k+1)g\le Hp_Z$. In fact in this range of $Q$ the positive $W_0$ correction in (1) can be omitted. We retain it for a direct invocation of the previous criterion.

## 2. The common core

Let $Y_s$ be the span of the first $k$ second-axis marks and $Y_0$ a complement of dimension $b_0=b-k$. Choose $k\le p\le a$, using the first $p$ rows as base and the remaining $a-p$ as spare. Let $t$ be a nonnegative integer such that
$$
        b_0<E'=E-t\le 2b_0,\qquad
        V=V'\oplus D_s,\quad \dim V'=E',\quad \dim D_s=t .
$$
We use core maps $F_i:Y_0\to V'$ on the base rows, whose joint kernel as a map of $\mathbb C^p\otimes Y_0$ will have a product basis. The remaining prescribed cells are the scalar reserve $X\otimes Y_s$, with the quotient there denoted by $(C,\psi)$ in $V'\oplus D_s$, zero on the $k$ marked diagonals.

If $t\le p+k-1$ and $p<a$ (or $t=0$), we can take $\psi$ and $C$ arbitrary general subject to these zeros, and prescribe general $b_0$-plane images in $V'$ for the first $k$ core rows. Indeed a general map on $\mathcal D$ projects onto $D_s$ on the scalar part of each $\mathcal D_i$, of dimension $a+k-2\ge t$. By subtracting scalar directions within each $\mathcal D_i$ from its private core cells we can kill the $D_s$ component of the core, using one joint automorphism fixing all scalar directions. Then the separate choices of bases on the private core cells suffice. Equivalently the space of normalized maps times the allowed groups dominates the initial record space, so dense normalized choices suffice. A separate normalization when $t=p+k$ will be given in §4.

Write $V'=V_0\oplus D_0$, with $V_0$ a general first plane, $\dim V_0=b_0$, and $\dim D_0=d=E'-b_0\in[1,b_0]$. Take $F_2$ an isomorphism onto a general second plane, with projection $P:Y_0\to D_0$ onto. Choose $F_1:Y_0\to V_0$ an isomorphism agreeing with $F_2$ on $\ker P$, and identify $V_0$ with $Y_0$ by $F_1$. Then
$$
                 F_1=(I,0),\qquad F_i=(A_i,P)\quad(2\le i\le p)
$$
with $A_i$ arbitrary general endomorphisms for $i\ge3$. Even for fixed $P$, their images are general planes: any plane projecting onto $D_0$ admits a parametrization with that projection. The first two rows span $V'$ with kernel the products $(e_2-e_1)\otimes v$ for a basis of $\ker P$. For $i\ge3$ use a simple-spectrum eigenbasis $(A_i-A_2)v=\lambda v$, with products $(e_i-e_2-\lambda e_1)\otimes v$. Private row coordinates prove independence and these products exhaust the core kernel. Simultaneous simple spectrum is a nonempty open over fixed $A_2$.

## 3. Scalar reserve with spare rows

Suppose $p<a$ and
$$
 0\le t\le p+k-1,\qquad T=\lfloor b_0/2\rfloor\ge k,\qquad
                    (a-p)T\ge (a-1)k-t .                    \tag{2}
$$

### 3.1. Scalar products

For each spare row $j>p$, the kernel of general $\psi$ restricted to the base and that row is spanned by the $k$ selected products and by products $x\otimes y$ with $x_j=1$.

Here is a proof with the marked points retained. Set $N=p+k-1$, the dimension of $\mathbb P^p\times\mathbb P^{k-1}$. Identify the two factors with polynomials of degrees at most $p$ and $k-1$. Take $N$ distinct nodes and first use all $N$ functionals $x(\xi)y(\xi)$. These functionals are independent by interpolation of products spanning all monomials through degree $N$. Partition the nodes into $I,J$ of sizes $p,k-1$. Take the product with first polynomial vanishing on $I$ and second on $J$, and all $p(k-1)$ products obtained by a single swap. These form a basis of the kernel: evaluation of the two factors separately on $I\times J$ detects each swapped product in its own unique coordinate; the original nonzero product has all these coordinates zero. All are transverse zeros on the Segre variety: at each node just one factor vanishes and the evaluations at the zeros of each factor are independent. The original and $k-1$ swaps involving distinct nodes on each side give $k$ products with independent lists of factors, so a change of bases puts them at the required diagonal marks.

For $t<N$ retain just $t$ equations. Add $N-t$ more products by changing one unused root at a time in the original factorization to a fresh root. These products have independent images in the discarded slots, and remain transverse for the retained equations. Thus for every $t\le N$ a basis of transverse products containing the marks exists for one system. It exists for general systems killing the same marks: the non-marked transverse points persist under small perturbations by the implicit function theorem, independence is open, and the existence condition is constructible. The fixed marks need not be moved.

For general such systems the non-marked basis products may be taken with $x_j\ne0$. Indeed the only products in the marked linear span are the marks themselves. Each non-marked point in $x_j=0$ thus imposes $t$ independent linear conditions on the permitted systems. The dimension of that non-marked zero locus for a general system is at most $N-1-t$ (empty if negative). A transverse non-marked zero has local dimension $N-t$ and hence can be moved off the hyperplane while retaining independence. Rescale the first factor. This proves the claim, simultaneously for the finitely many rows by intersecting generic opens. The marks themselves are deliberately retained even when $t=N$.

The common scalar kernel $K_0$ on the base has dimension $pk-t$ (the maps on the unmarked base cells are general and $pk-k\ge t$ here). Each restricted kernel $K_j$ maps onto the $k$ directions in row $j$, with kernel $K_0$. First take the marks and $k$ products with $x_j=1$ for each spare whose projections give a basis on that row. Add a further $(p-1)k-t$ products greedily: until the whole common kernel is accounted for, every $K_j$ has a vector outside the current span, so its spanning products suffice. Since $T\ge k$ and (2) holds, never exceed $T$ products per spare. This gives a basis of the full scalar kernel: its size is $ak-t$ and the excluded marks are counted only once. Each of the $(a-1)k-t$ products besides the marks has first factor $x=e_j+x_0$ with $x_0$ on the base.

### 3.2. Lifting all prescriptions at once

For each such product take two free core slots $v_1,v_2\in Y_0$ on its spare row $j$. Choose a common scalar $\lambda$ so that for each product
$$
 (v_1,v_2)\longmapsto (F_{x_0}+\lambda F_1)v_1+
                       (F_{x_0}+\lambda F_2)v_2,
 \qquad F_{x_0}=\sum_{i\le p}x_iF_i
$$
is onto $V'$. The leading coefficient test uses $F_1,F_2$ jointly onto. Prescribe the displayed sum to equal $C(x\otimes y)$. These values are independently free for $C$ killing the marks, because the chosen scalar products modulo the marks are independent. The slot prescription is therefore dominant jointly, and remains so after asking the slots within each spare row to be linearly independent, a nonempty open by (2). This argument varies the slots **before** fixing the general values of $C$.

Define the spare core map $G_jv_i=\lambda F_i v_i$ on each of its assigned slots, and zero on a basis completion. The new core products $(e_j-\lambda e_i)\otimes v_i$ and the zero-slot coordinate products account for every kernel increment by projection onto row $j$. Each scalar product now lifts to the genuine kernel product $x\otimes(y-v_1-v_2)$. Together with the diagonal marks and core products they are independent by scalar projection and total $ab-E$ in number. The quotient is onto since the core spans $V'$ and $\psi$ spans $D_s$. This proves dominance under (2).

## 4. Two endpoint constructions for seven rows

### 4.1. Six marks and twelve scalar equations (M+C)

Take $a=7,\ p=k=6,\ t=12$, $3b/2\le E\le2b$, $b\ge350$. Here $t=N+1$ in §3.1. Instead fix once and for all the scalar quotient of $\mathbb C^7\otimes\mathbb C^6$ by the following thirty independent products. Start with the six marked diagonals. Generate a sequence starting at $z=1$, replacing $z$ by $48271z\bmod 2147483647$ **before** each output, then output $z\bmod1009$ as an ordinary integer. For each of 24 products take six successive outputs followed by $1$ as first vector, then the next six outputs as second vector. Use the same unreset sequence.

The rank of the thirty products is 30. On each marked scalar tangent the quotient has rank 11, and its six annihilator lines in the dual of the quotient are independent. Exact check: in row-major order with indices starting at zero, append to the thirty rows every unit vector on the indicated row and column of a mark, and take the null vector of this augmented matrix normalized at its only free coordinate. Over $\mathbf F_{1009}$ the six augmented ranks are all 41, the free columns are $41,41,41,41,41,40$ and the resulting six null vectors have pivot columns $1,2,3,4,5,8$. The replay uses only modular Gaussian elimination. These are maximal possible ranks by counting dimensions and the included marks. The independent rows and pivot columns give invertible minors over the localization at 1009, so the normalized null vectors lift with independent reductions and the statements hold in characteristic zero.

Let $\psi$ be this fixed quotient onto $D_s$, with independent annihilator covectors $\lambda_i$ at the marked scalar domains. For a general initial record $\Phi$, the 36 scalar non-diagonal images are independent jointly with the $b_0$ core images of any **one** marked row, since $36+b_0\le E$. There is a projection $\theta:V\to D_s$ giving $\psi$ on these scalar images and satisfying $\lambda_i\theta\Phi=0$ on the corresponding private core for each $i$. Indeed extend the independent $\lambda_i$ to a dual basis of $D_s$, and extend the desired functionals one by one using this single-row independence. Surjectivity is already forced by the scalar images. Thus the projection of each private row lies in the 11-dimensional image of its scalar tangent. Use one simultaneous scalar shear as in §2 to kill the core projections, and identify $\ker\theta$ with $V'$. Normalized maps with this fixed $\psi$ and variable scalar lifts and core maps, times the allowed groups, therefore dominate all records. The 24 unmarked products have $x_7=1$ and cost 48 core slots, at most $b_0$. Apply §§2 and 3.2 directly.

### 4.2. Seven marks without a spare row (M)

Take $a=p=k=7,\ t=0,\ 4b/3\le E\le3b/2$, $b\ge350$. The common core of §2 still applies. Fix general core image planes $U_i$ for all seven rows. For $i\ge3$, maps $F_i=(A_i,P)$ with values in $U_i$ form an affine family with difference space $\operatorname{Hom}(Y_0,S_i)$ for $S_i=U_i\cap V_0$. Here $S_i$ are general subspaces of dimension $s=2b_0-E$ in $V_0$, so $\sum_{i=3}^7 S_i=V_0$ by $5s\ge b_0$. Generality follows by the transitive action of $\mathrm{GL}(V_0)$ fixing the projection. First allow the entire affine families, without imposing injectivity.

For each scalar column $y_l$ complete its marked first vector $e_l$ to a basis by six vectors $x$ with all coefficients nonzero and $\mu_x=\sum_{i\ge2}x_i\ne0$. For the resulting 42 products $x\otimes y_l$, take linearly independent private vectors $v_{xl}\in Y_0$. The values $F_xv_{xl}$, $F_x=\sum_i x_iF_i$, can be prescribed generically and jointly. Their $D_0$ components $\mu_xPv_{xl}$ are general since $P$ is onto and independence of the 42 vectors is a nonempty open. For each fixed independent list, varying the $A_i$ with $i\ge3$ permits arbitrary and independent $V_0$ components, by the sum of the $S_i$ and the nonzero coefficients. Thus the prescription is dominant jointly with the variable planes $U_i$. Injectivity and simple spectrum are nonempty open conditions on this irreducible affine bundle over general planes, by §2 (unrestricted $A_i$ already give dense planes); imposing them preserves dominance. With $C(x\otimes y_l)=F_xv_{xl}$, the products $x\otimes(y_l-v_{xl})$ together with the marks supply the whole scalar increment, independent modulo the core. This proves the last required dominance.

## 5. Exact width estimates

Let $x=E/b,\ \rho=L/b$. We need only $f\ge10$, $L<f^2$ by AXIS_SUM, and $c>L$. By SHARED_SPINE it suffices to take $x>4/3$ when $7\le a\le10$, and $x>3/2$ when $a\ge11$. Use:
$$
\begin{array}{c|c|rrr|c}
 a& x& k&p&t&\text{realization}\\ \hline
 7 &[4/3,3/2]&7&7&0&4.2\\
 7 &[3/2,2]&6&6&12&4.1\\
 8\ldots10 &[4/3,3/2]&7&7&0&3\\
 8\ldots10 &[3/2,2]&6&7&12&3\\
 a\ge11,\ b\ge4a &[3/2,2]&9&10&18&3
\end{array}
$$
The core bounds are immediate. For §3 the slot inequalities hold at the smallest stated $a$ for each row with $b=350$, and their margins increase with either variable.

For a reproducible scalar check let $a_*$ be the first axis lower bound in the row and let $x_-,x_+$ be its endpoints. Use respectively
$$
 \rho_*=(1+5/350,1+5/350,1+8/350,1+8/350,5/4),
       \qquad w_*=(11,10,14,13,17).
$$
Since $c/L>a/(x+1/b)-1$ from the critical floor,
$$
 C_0\le T(x):=x+\frac{x}{x-\rho_*}
             \left(1+\frac{x+1/350}{a_*-2x-2/350}\right).
$$
This is convex on each interval: besides an affine part the partial fractions have positive coefficients on $1/(x-\rho_*)$ and $1/(a_*-2x-2/350)$. Bound the right side of (1) above by
$$
 \frac{350-k+1}{350-2k+2}\left[
        \max(T(x_-),T(x_+))+
        \frac{(x_+-1)w_*}{350(a_* /(x_++1/350)-1)-w_*}
 \right].
$$
In the first four rows $w_*$ bounds $W_0$; for the last, $(a+6)/(a/(x_++1/350)-1)$ decreases in $a$, giving the displayed bound at 11. By rational substitution the five strict upper bounds are respectively $6.929,5.847,6.829,5.685,8.846$, less than the corresponding $k$.

It remains to cover $b<4a,\ a\ge11$. Take $k=\lceil2\sqrt b\rceil,\ p=k+1,\ t=2k$ in §3. Since $b\ge350$, $k<.11b$ and $k+1<.115b$; hence $a-p>.54a$, $\lfloor b_0/2\rfloor>.44b$, so (2) holds, and $b_0<E'\le2b_0$. Here $a\ge88,\ U<.025,\ W_0<.6L$ and $c/L>42$, hence $W_0/(c-W_0)<.02$. By $f>\sqrt L$, $1/(Q-1)<\sqrt{2b}$. Thus the right side of (1) is at most
$$
         1.15\big(2.02+1.025(1+\sqrt{2b})\big)< 2\sqrt b
$$
for every $b\ge350$ (divide by $\sqrt b$). This completes the scalar test.

All realizations here use actual independent rank-one radials. Full critical tangent rank over $\mathbb C$ gives an integer-coefficient nonzero maximal minor of total degree at most $2abc$, hence a witness on the integer grid $\{0,\ldots,2abc\}$ by successive univariate interpolation.

**O.** The present proof alone does not cover $E>2b$, widths below 350, or the remaining small-axis ranges $a=5,6$. The finite check only certifies the one auxiliary scalar construction used uniformly in §4.1.
