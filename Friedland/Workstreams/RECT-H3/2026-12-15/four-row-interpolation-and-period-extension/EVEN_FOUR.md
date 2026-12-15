# A two-plane degeneration and polynomial interpolation: all four-row formats of even critical rank

**Claim.** Suppose $4\le b<c<3(b-1)$, $r=\lceil 4bc/(b+c+2)\rceil$ is even. Then the actual tangent matrix with $r$ labels on $4\times b\times c$ has full rank over characteristic zero. This gives the rectangular H3 witness by the ordinary maximal-minor grid bridge. The proof below uses no growing finite verification. The endpoint $c=b+2$ need not be reproved.

Put
$$
 m=r/2,\quad D=m-b,\quad d=D+2,\quad k=2b-m,\quad \ell=c-m .
$$
The monotonicity in $c$ and the two endpoints give $2b\le r\le3b-2$, while $c<r$ and $m<c$. Hence $D\ge0,\ k\ge d,\ \ell\ge1$, and
$$
 md-k\ell=m(b+c+2)-2bc\ge0.
$$
When $D=0$, one has $c\le b+2$. For $c=b+1$ use the $b$ coordinate slices of the middle factor with two labels each. On any one slice the own two labels force the bilinear conormal on the first and third factors to descend to dimensions $2,c-2$, and the other $2b-2=2(c-2)$ generic radial pairs kill it. The finitely many open conditions intersect. The case $c=b+2$ is the established boundary theorem. Assume $D\ge1$ below.

## 1. Degeneration and genuine constraint rows

Write $A=G\oplus H$ with both summands two-dimensional. Use two sets $I,J$ of $m$ labels with first factors initially in $G,H$, respectively. For $i\in I$ put $x_i=(1,t_i)$, with distinct finite $t_i$, and let $Y=(y_i)$ have rank $b$. Impose the corresponding open conditions on $J$ as well. The third factors in each set independently have rank $m$. Deform $x_i$ to $x_i+\lambda x'_i$ with $x'_i\in H$ for $I$, and interchange $G,H$ for $J$.

Consider a conormal $F$ annihilating the tangent matrix at $\lambda=0$, with summands $F_G,F_H$. The B-arm of $i$ and C-arm of any other $j\in I$, evaluated at $y_j,z_i$ respectively, imply $F_G(e_2,y_j,z_i)=0$ by subtraction and division by $t_j-t_i$. At $j=i$ this follows by the A-arm. Since $Y$ has rank $b$, we have $F_G(-,-,z_i)=0$. Likewise $F_H$ vanishes on all $z_j$ for $j\in J$. Hence $F_H$ is a map
$$
 C/\langle z_j:j\in J\rangle \longrightarrow
 K=\mathrm{ann}\{x_j\otimes y_j:j\in J\}\subset(H\otimes B)^*
$$
by the C-arms of $J$. Generically the dimensions are $\ell,k$. Write $\zeta_i$ for the class of $z_i$. For $i\in I$ there are the two actual A-arm rows
$$
 \langle h\otimes y_i,F_H(\zeta_i)\rangle=0\qquad(h\in H).
$$

For $w\in\ker Y$, the following combination of actual rows is identically zero at $\lambda=0$ for every test form, not just the conormal:
$$
 w_i A_i(e_2)+\sum_{j\in I,\ j\ne i}
 \frac{w_j}{t_j-t_i}\{ C_j(z_i)-B_i(y_j)\}.
$$
Here $A_i(u),B_i(v),C_i(s)$ denote contraction at the label with the indicated factor replaced. Its derivative is the row
$$
 \left\langle\sum_{j\ne i} w_j\frac{x'_j-x'_i}{t_j-t_i}\otimes y_j,
 F_H(\zeta_i)\right\rangle . \tag{1}
$$
It suffices to show the two A-arm rows and the $D$ derivative rows per $i$ kill $F_H$ generically. Indeed the exchanged argument kills $F_G$; these two nonempty opens in the same unrestricted parameters intersect. To see why this suffices, a nonzero kernel over the rational function field in $\lambda$ would yield, after clearing denominators and removing a common power of $\lambda$, a nonzero constant term $F$ in the original kernel. The row combinations vanish identically at order zero, so their first derivatives must vanish on $F$, a contradiction.

## 2. Freedom of the quotient and polynomial bins

The quotient $P:H\otimes B\to K^*\cong\mathbb C^k$ can be treated as a general linear map. Indeed a nonempty open set of surjections $P$ has kernel spanned by $2b-k=m$ rank-one vectors with first factors in $H$. For the example pencil
$$
 P((1,t)\otimes y)=(y_{j+1}-ty_j)_{j=1}^{k},
$$
take $k+2$ distinct values of $t$ with $y=(1,t,\ldots,t^k,0,\dots,0)$ (independent tensors by Vandermonde), and two further distinct values for each unused coordinate axis with $y$ that axis. These $m$ products are independent and the pencil has rank $k$ at each chosen value. They deform rationally for nearby $P$ by solving with the same pivot sets and fixed free coordinates. The resulting nonzero minor gives the required open. Thus any nonzero surjectivity minor in the unrestricted $P$ variables suffices by intersection. Also $\zeta_i$ can be treated as arbitrary $\ell$-vectors when testing this direction.

We first record the desired bin data. Set
$$
 m'=\lceil k\ell/d\rceil\le m,\qquad m'=q\ell+v,\quad0\le v<\ell .
$$
Here $q\ge1$. Lay out $k$ columns each of length $\ell$ in a line, then cut it into consecutive bins of length $m'$ except for a possibly shorter final bin. There are at most $d$ bins; pad with empty ones to $d$. For a bin, its width $n$ is its number of incident columns (positive overlap only). Then $n\le q+2$, and the sum of all widths is at most $k+d-1$. The first bin has width $q$ if $v=0$, otherwise $q+1$. There are at least three nonempty bins: if $v=0$, use instead any balanced allocation to $d$ bins with positive widths at most $q$ (possible since $k\ge d$). When $v>0$ and $q\ge\lceil k/d\rceil$, use that same balanced allocation. Otherwise $k>qd$ and $k\ell/m'>(3q+1)/(q+1)$ with the weak numerator bound $k\ge3q+1$ and strict denominator bound $m'<(q+1)\ell$, proving the assertion.

We will realize $d$ bins of scalar equations. For each bin of width $n>0$, at every $i$ its row has the form
$$
 \langle V(t_i), F_H(\zeta_i)\rangle=0,\qquad
 V(T)\in\mathbb C^k[T],\quad \deg V<n, \tag{2}
$$
where all coefficients of all bin polynomials may be chosen independently. As usual a vanishing parameter limit after invertible row scalings is sufficient.

Assign the first bin to a derivative row and reserve any two *other* nonempty bins for the two ordinary A-arm rows. Let $n_1,\ldots,n_D$ denote the derivative widths, including any zeros, and let $n_*,n_{**}$ denote the reserved widths. Then
$$
 e=b-\sum_{j=1}^D n_j\ge n_*+n_{**}-1\ge\max(n_*,n_{**})
$$
since $b=k+D$. Set $u=1+\max_j n_j$ using only derivative widths, ordering the largest first if necessary. The $m$ exponents $0,\ldots,m-1$ are divided into an initial block of length $e$, followed by $D$ successive blocks of length $n_j$, each followed by one omitted marker $a_j$. The count is $b+D=m$. In particular $a_1=e+n_1\ge u-1$.

For any distinct nonzero $t_i$, put $H_0(T)=\prod_i(T-t_i)$, and $P_s(T)$ the polynomial part of $H_0(T)/T^{m-s}$ for $0\le s<m$. These polynomials are monic of degree $s$. Choose $y_i$ with coordinates $P_s(t_i)$ for all unmarked $s$. For a marker $a$, let $w_{a,i}$ be the coefficients of the linear functional extracting the $P_a$ coordinate of the unique interpolating polynomial of degree $<m$ from its values at the $t_i$. The $D$ vectors $w_a$ are a basis of $\ker Y$. For $0\le l\le u-1$,
$$
 \sum_i w_{a,i} t_i^l P_s(t_i)=\mathbf1_{s+l=a}.
$$
Indeed multiplication by $T$ sends $P_s$ to $P_{s+1}$ plus a constant modulo $H_0$ (take $P_m=H_0$); after $l$ steps the error terms have degree $<l\le a_1$.

Take $x'_i=t_i^u h_1$ for a basis $h_1,h_2$ of $H$. Complete the missing $j=i$ term in (1) with the divided-difference derivative value; it is an ordinary A-arm multiple. The coefficient on $h_1\otimes e_s$ of this completed row at marker $a$ is
$$
 \sum_{l=0}^{u-1}t_i^{u-1-l}\mathbf1_{s+l=a}.
$$
On its own preceding block of width $n_j$ the coefficients thus range through $n_j$ consecutive powers of $t_i$, with common factor $t_i^{u-1-n_j}$. Earlier blocks might occur, but not the initial block because $n_1=u-1$ and $a_1=e+n_1$. There are no later blocks.

In $P$, assign the $h_1$ and $h_2$ images of the initial block to the two reserved polynomials, using the monic basis $P_s$. Put the remaining $h_2$ images zero and choose the $h_1$ images on derivative block $j$ to be its desired coefficient vectors times $\epsilon^{D-j+1}$. Divide its row by $\epsilon^{D-j+1} t_i^{u-1-n_j}$ for nonempty blocks. In the limit earlier blocks disappear, and in the ordinary A-arm rows all derivative blocks disappear. This is exactly (2) simultaneously in all bins. Empty derivative rows may be ignored. This proves the realization claim.

## 3. Extension rank including arbitrary rounding

Only the first $m'$ test indices are needed. Write $X_j\in\mathbb C^\ell$ for row $j$ of the unknown map $F_H$. On a bin incident to $n$ columns, choose the coefficients of $V$ supported on these columns, forming an invertible $n\times n$ matrix there. Thus its scalar tests are
$$
 \zeta_i^t f(t_i)=0,
$$
where the coefficients of the vector polynomial $f$ of degree $<n$ are the incident $X_j$ in any chosen order. If there is an incoming split column put it in the constant coefficient; if there is an outgoing split column put it in degree $n-1$. These are distinct if both exist because a complete bin has length at least $\ell$.

Let $U$ denote the first $\ell-v$ coordinate subspace and $W$ the last $v$ coordinate subspace. Let $S$ be the cyclic permutation advancing indices by $v$ modulo $\ell$, multiplied on the right by an invertible diagonal matrix. Form
$$
 M(T)=I+S\,\mathrm{diag}\big(T^q I_{\ell-v},T^{q+1} I_v\big).
$$
For generic diagonal scalings, the determinant has $m'$ simple nonzero roots: each cycle contributes a binomial $1+\alpha T^N$ up to the sign absorbed by $\alpha$, with $N$ the sum of the positive degrees in that cycle, and the cycle products can be chosen independently. Take these roots as $t_i$ and nonzero left nullvectors as $\zeta_i^t$. Extra $t_i$ can be arbitrary distinct nonzero points outside this set.

The scalar tests hold exactly when $f=M g$ with $g$ a polynomial vector. Indeed $\mathrm{adj}(M)f$ vanishes at every simple root and hence is divisible by $\det M$. Independence of the leading columns shows that if $\deg f<n$, then the $U,W$ components of $g$ have degrees $<n-q,<n-q-1$, respectively. In particular all bins of width $\le q$ force every incident $X_j=0$. This settles the balanced cases, including $v=0$.

For the remaining bins use the following induction through the cuts. Suppose the incoming split column has $s$ entries still to cover in the linear layout ($0<s<\ell$); write $s=0$ when there is no such column. The inductive assertion is that its vector is supported in the **last $s$ coordinates**. This concerns the unknown vector in a hypothetical solution, not a count of equations. All implications below have the additional property that if the outgoing vector vanishes, then all vectors in the current bin vanish.

* For a complete bin with $s=0$, the width is $q+1$. One has $g\in U$ constant, so the outgoing vector $Sg$ is in the last $\ell-v$ coordinates, as required. It determines the whole bin.
* For a complete bin with $s>v$, its width is $q+1$. Again $g\in U$ constant; it is the incoming vector and is supported in the intersection of $U$ with the last $s$ coordinates. Its image $Sg$ lies in the last $s-v$ coordinates, exactly the remaining length after this cut.
* If $s=v>0$, its width is $q+1$ and there is no outgoing split. The intersection just described is zero, so the whole bin vanishes.
* For a complete bin with $0<s<v$, the width is $q+2$. Write $g=u_0+T u_1+w$ with $u_0,u_1\in U$, $w\in W$. The incoming constant term $u_0+w$ is in the last $s$ coordinates, so $u_0=0$ and $w$ lies in the last $s$ coordinates. The outgoing leading term is $S(u_1+w)$, lying in the last $\ell-v+s$ coordinates, exactly the remaining length. Its vanishing forces both $u_1,w$ to vanish.
* A final shorter bin has no outgoing split. If its width is $q+1$, it must have an incoming part of length $s\le v$ since the other $q$ columns are complete. The same zero-intersection argument applies. Otherwise its width is $\le q$, already settled.

At every cut without an outgoing vector, backward substitution kills the whole preceding chain. Thus the test system has zero kernel. The bin realization, quotient openness and actual derivative argument give the theorem.

**Scope.** This is an argument for arbitrary four-row dimensions of even $r$, including exact critical budgets, not a claim for odd $r$ or for all H3. It imports only the stated boundary case and the usual tangent/minor bridge; the general argument does not assume earlier constructive filters or direct-sum conjectures. The separate checker is a regression for the interpolation identities and integer routing, not an assumption in the proof.
