# Bounded matrix spans: a contact sweep and a Macaulay bound

In strict rectangular H3 set $S=a+b$, $L=S-2$, $r=\lceil abc/(L+c)\rceil$, with $4\le a\le b<c<(a-1)(b-1)$. All dimensions of vector spaces, affine cones, and ranks below are over $\mathbb C$.

**Theorem.** Suppose the general tangent-space sum at $r$ general Segre points has positive codimension $\nu$. Choose a general trilinear form $T$ in its annihilator, viewed as $T:C\to A^*\otimes B^*$, and put $P=T(C)$, $p=\dim P$, $k=\operatorname{rank} Tz_i$, the common labelled rank. Suppose $P$ lies entirely in the locus of matrices of rank at most $k$. For $k\ge4$ one must have $p\ge k+2$. More generally the necessary bound (4) below holds without any upper cutoff on $p$. The earlier support argument already excludes the bounded cases $k=2,3$; see [SMALL_SLICE.md](../uniform-high-rank-support-cutoff/SMALL_SLICE.md).

## 1. Exact tangent space of the family of forms

Use the affine bundle of tangent annihilators (fiber dimension $\nu$) on the constant-rank open of the $r$-fold product of Segre varieties. Let $\mathcal T$ be the closure of its image in the space of forms. It is irreducible and all its forms satisfy $\operatorname{rank} T\le p$ in the $C$ flattening and $\operatorname{rank} Tz\le k$ for every $z$, by closedness. Work at a general smooth $T\in\mathcal T$. Let
$$
 X_T=\{([x],[y],[z]):\operatorname{rank} Tz=k,\ (Tz)y=0,\ x^t(Tz)=0\}.
$$
This is a smooth irreducible product of projective kernel bundles over an open of $\mathbb P C$, of codimension $2k$ in the Segre variety. Let $N_T$ denote its **vector** span in $A\otimes B\otimes C$. Restrict the original incidence to the nonempty open where the labelled ranks are $k$. Its fibers over $T$ lie in $X_T^r$, so $\dim\mathcal T\ge 2kr+\nu$.

For any tangent direction $\dot T$ to $\mathcal T$, differentiating at a fixed $z$ of rank $k$ gives $x^t(\dot T z)y=0$ for every kernel pair. This is just the rank tangent condition in a pivot chart. Thus $T_T\mathcal T\subset N_T^\perp$. At the given $r$ marks the affine Segre tangents have sum of dimension $abc-\nu$. Replacing each by the affine tangent of $X_T$ loses at most $2k$ per mark, and the new sum lies in $N_T$. This proves
$$
 T_T\mathcal T=N_T^\perp,\qquad \dim\mathcal T=abc-\dim N_T=2kr+\nu.       \tag{1}
$$

Let $D$ be the closure of the image of $X_T$ in $\mathbb P A\times\mathbb P B$, and $H$ the space of bilinear forms vanishing on $D$, with $d=\dim H$. Then $P\subset H$: apply the same rank tangent calculation to the pencil $Tz+\lambda Tz'$ for arbitrary $z'$. If $p<c$, (1) gives the reverse inclusion. For $G\in H$ and any $\lambda\in C^*$ the map $\lambda\otimes G$ annihilates $N_T$, hence belongs to $T_T\mathcal T$. The rank-$p$ flattening tangent condition forces this map to take $\ker T$ into $P$. Choose $\lambda$ nonzero on $\ker T$ to get $G\in P$. Thus $d=p$ when $p<c$.

## 2. Restricting the free variables to $n=k+1$

For a general $n$-plane $C'\subset C$ the swept pairs from $X_T$ with $[z]\in\mathbb P C'$ still have closure $D$. When $p\le n$ this is immediate from $T(C')=P$. For general $p$ here are details. At a general triple put $w=\operatorname{rank}(G\mapsto (Gy,x^tG))$ on $P$. A fiber over the pair in $X_T$ is an open in a projective linear space of dimension $c-w-1$. In bases with $Tz=\operatorname{diag}(I_k,0)$ and $x,y$ in the bottom blocks, the two outputs belong to mutually dual $k$-blocks. They form a totally isotropic subspace of their direct sum: for $G=\left(\begin{smallmatrix} A&Q\\ R&0\end{smallmatrix}\right)$ the coefficient of order two in the Schur complement gives $RQ=0$. Hence $w\le k$. Choose $C'$ containing $z$ and $w$ lifts of independent outputs. The projection from the restricted kernel bundles to the pair space then has differential rank $L-2k+w=\dim D$, by the same fiber calculation (the scheme fiber is open in a linear space). This persists on a nonempty open of the irreducible family of triples with a chosen $n$-plane through $z$, so it holds for general $C'$.

Write $N'$ for the span of these restricted triples. In the quotient by $A\otimes B\otimes C'$ the image of $N_T$ contains $\langle D\rangle\otimes(C/C')$: for a general swept pair the linear space of allowed $z$ maps onto $C/C'$ since its defining outputs already have rank $w$ on $C'$, and the rank-$k$ open is dense in it. Therefore
$$
 \dim N_T\ge(c-n)(ab-d)+\dim N'.                                     \tag{2}
$$

## 3. Leading free-kernel coefficients

Parametrize the two kernels rationally on a pivot chart for $Tz$ with $z\in C'$. Take free coordinates $\alpha_1,\dots,\alpha_{a-k}$ for $x$ and $\beta_1,\dots,\beta_{b-k}$ for $y$, multiplying both vectors by the common determinant of the pivot block to clear denominators. Their coordinates are now polynomials homogeneous in $z$ of degree $k$ and linear in their respective free coordinates. Write $U,V$ for the spans of the coordinates of $x,y$ and $UV$ for the span of their products. Because $D$ contains the original marks which span each factor, and is swept by this chart,
$$
 \dim U=a,\qquad\dim V=b,\qquad\dim UV=ab-d,\qquad\dim N'=\dim \mathbb C[z]_1 UV .
$$
Filter $U$ by leading free coordinate in the order of the $\alpha_i$; that is, at step $i$ take the space of coefficients of $\alpha_i$ among elements whose earlier coefficients vanish. Write its dimension as $1+u_i$; it is at least one because the cleared coordinate corresponding to $\alpha_i$ is the pivot determinant times $\alpha_i$. Use $1+v_j$ similarly on $V$. Thus $\sum_i u_i=\sum_j v_j=k$. Do the same with $UV$ using lexicographic order on $(i,j)$ and call the coefficient dimensions $N_{ij}$. These leading spaces contain products of the two corresponding leading spaces. Taking distinct leading monomials in $z$ and multiplying the first list by the smallest of the second, then the second list by the largest of the first, gives at least $1+u_i+v_j$ independent products. Consequently
$$
 N_{ij}\ge1+u_i+v_j,\qquad
 \sum_{ij}(N_{ij}-1-u_i-v_j)=k^2-d.
$$
In particular $N_{ij}\le1+2k+k^2-d\le n^2$.

Let $M(n,N)$ be the minimum size of the upper shadow by the $n$ variables of $N$ same-degree monomials (with degree sufficiently large). We use Macaulay's theorem, in the form of [Murai, equation (1)](https://arxiv.org/pdf/math/0504429#page=2): the lower bound is the binomial growth $N^{\langle n-1\rangle}$, attained by lex segments. Taking leading monomials in each coefficient space yields $\dim N'\ge\sum_{ij}M(n,N_{ij})$, since multiplication by $z$ preserves leading free coefficients.

For $1\le N\le n$, $M(n,N)=nN-\binom N2$. For $n\le N\le n^2$ one has
$$
 M(n,N)\ge (n+1)N/3+n(n+1)/6 .
$$
Indeed, peel the first block of size $n$ for $N<\binom{n+1}2$, or $\binom{n+1}2$ otherwise, in the binomial formula; at $n^2$ the second decomposition still applies since $n^2<\binom{n+2}3$ for $n\ge3$. The block contributes $\binom{n+1}2$ or $\binom{n+2}3$, respectively. The remainder $t\le\binom n2$ contributes $M(n-1,t)\ge(n+1)t/3$: realize it by lex quadratics in $n-1$ variables. Send weight $e_j+1$ from each quadratic of exponent vector $e$ to its $j$-th multiple. Total outgoing weight is $n+1$ per quadratic and each cubic receives at most three.

Thus for any $0\le s\le\min(k,N-1)$,
$$
 nN-M(n,N)\le \frac{n}{2}s+\frac{2n-1}{3}(N-1-s).                     \tag{3}
$$
The right side is smallest at the largest allowable $s$, where this is precisely the preceding bound for $N\ge n$ and follows from $\binom N2\le n(N-1)/2$ otherwise. Apply (3) with $s_{ij}=\min(k,u_i+v_j)$. Since $(u+v-k)_+\le uv/k$ for $0\le u,v\le k$, the sum of the $s_{ij}$ is at least $k(S-2k)-k$. Combining (1)–(3) gives the uniform necessary inequality
$$
 2kr+\nu\ \le\ cd+
 \frac{k(k+1)}2(S-2k)+\frac{2k+1}3(k^2-d)+\frac{k(k-1)}6.            \tag{4}
$$

## 4. Exclusion of every $p\le k+1$ for $k\ge4$

Here $p<c$ so $d=p$. As $c>(2k+1)/3$, the right side of (4) is at most its value at $d=k+1$:
$$
 B=(k+1)\left(c+\frac{kS}{2}-\frac{(2k+1)(k+2)}6\right).
$$
We claim $2kr\ge B$. At the upper endpoint $Z=ab-S$, the real rank $abZ/(ab-2)$ exceeds $Z+1$ but may be below $Z+2$; thus for a concavity argument we use the real rank directly. Namely
$$
6(2kabZ/(ab-2)-B)=
6(k-1)Z- (k+1)[3kS-(2k+1)(k+2)] +24kZ/(ab-2).
$$
This is increasing in $a,b$ for $a,b\ge k+1$ since $6(k-1)(b-1)-3k(k+1)>0$ and $Z/(ab-2)$ increases there. At $a=b=k+1$, put $x=k-4$. The expression equals
$$
 36+27x+13x^2+2x^3-\frac{48k^2}{k^2+2k-1},
$$
positive at $k=4$ and for $k\ge5$ since the fraction is less than $48$.

At $c=b+1$, $2kabc/(L+c)-B$ is concave in $a$. Put $y=b-k-1$. At $a=k+1$, multiply the difference by $6(k+2b)/(k+1)$ to obtain
$$
 12+36x+7x^2+(72+54x+7x^2)y+(12+6x)y^2.
$$
At $a=b$, multiply by $6(3b-1)$ to obtain
$$
 60+192x+71x^2+7x^3+(450+375x+87x^2+6x^3)y
 +(318+156x+18x^2)y^2+(48+12x)y^3.
$$
Both are positive. Concavity in $c$ on $[b+1,Z]$ now proves $2kr\ge B$, contradicting $\nu>0$ in (4). This excludes the stated bounded branch, not the whole generic obstruction.
