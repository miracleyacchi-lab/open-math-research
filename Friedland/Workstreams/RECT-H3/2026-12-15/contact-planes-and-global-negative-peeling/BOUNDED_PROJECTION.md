# Projection rigidity and finite reduction of the bounded Gale branch

**Status M (paper argument).** For a generic bounded obstruction with $p\ge6$ we prove
$$
 b<9k,\qquad k\ge64\Longrightarrow b<4k.
$$
Combining with the existing G9/G12/G14/G17 theorem, such an obstruction must have
$$
 k\le435,\qquad a\le436,\qquad b\le1739,\qquad c\le2172.
$$
This is a finite reduction, **not** an enumeration of the remaining box. It does not exclude the nonbounded branch. Independently of the bounded hypothesis, the last section proves H3 for the entire band $a\ge437,\ b\le4a,\ c<L$.

## 1. Setting and inputs

Use complex dimensions, $4\le a\le b<c<(a-1)(b-1)$, $S=a+b,\ L=S-2,\ r=\lceil abc/(L+c)\rceil$. Suppose the tangent span at $r$ general Segre points has positive codimension $\nu$ and a general annihilator $T:C\to A^*\otimes B^*$ has image of dimension $p\ge6$, consisting entirely of matrices of rank at most the generic marked rank $k$. The established bounded-span route leaves $k\ge4,\ k+1\le a,\ p=c<d,\ c<L$. We recall its inputs.

At main snapshot c703cfc34e3274b24fd9f8cbdc486789e953cd23, use the following files relative to the 2026-12-15 RECT-H3 directory:

* all-equality-and-negative-transfer/BOUNDED_MACAULAY.md (blob d96ab66749461514f9c63d63b3e898e0b021427e), especially the incidence dimension (1);
* non-equality-routing-and-bounded-obstructions/BOUNDED_SATURATION.md (0449d964ef2bcb8781a8113e2023831af7e9d526), §§1–3, especially (5), (6), (7), and the $d\le c$ exclusion there and in BOUNDED_SMALL.md (73c4fc4a1729c90362661dcac4955da9c4ebb97a); BOUNDED_GAIN.md (b8dde0384fe077b20c6a18f373d83d39341de709) for $c<L$;
* all-small-positive-offsets/PROOF.md (3705dee3c1521fbc6f5561b1a339b5919b975264), final consequence of G9/G12/G14/G17, only for §5.

In particular the closure $\mathscr D$ of pairs of projective left and right kernels of rank-$k$ members of the image has full bilinear annihilator $H$, of dimension $d$. The space $H$ itself has upper rank $k$ and sweeps precisely $\mathscr D$. Put $K=k(k+1)/2,\ \lambda=(2k+1)/3$. Then
$$
 d\le K,\quad \nu\ge cd-kr,\quad 2kr+\nu\le K(S-\lambda)+(c-\lambda)d. \tag{1}
$$
Let $\mathcal Y$ be the closure of the family of $H$ in the Grassmannian. It is a rational image on a dense open: express the kernel vectors on a rank pivot chart with free variables and take the kernel of the resulting coefficient matrix for bilinear forms. Thus it is irreducible, and (1) of BOUNDED_MACAULAY, allowing at most $cd$ parameters for a map $C\to H$, gives
$$
 \delta:=\dim\mathcal Y\ \ge\ 2kr+\nu-cd\ \ge\ kr. \tag{2}
$$

## 2. Projection rigidity

Let $X$ be the first projection closure of $\mathscr D$. The marks imply that $X$ spans $\mathbb P A$. For general $x\in X$ put $L_x=H^t x\subset B^*$, $f=\dim L_x,\ q=k-f,\ H(x)=\{G\in H:G^t x=0\}$. Then $X$ has codimension $q$ by the left-kernel incidence with the rank-$k$ open in $\mathbb P H$; a general fiber is open in dimension $d-f-1$. Write $T_x$ for the affine tangent of the cone over $X$ at a representative. As in the saturation proof, $G^tT_x\subset L_x$ for $G\in H(x)$, by differentiating the constant rank of evaluation on $X$. Most importantly,
$$
 H=\{G:G^t x\in L_x\ \text{for general }x\in X\}. \tag{3}
$$
Indeed the right side vanishes on the dense open of pairs $(x,y)\in\mathscr D$ since $L_x$ annihilates $y$. The opposite inclusion is tautological.

Consider any $(f+1)$-plane $P_0\subset H$ which has evaluation rank $f$ at a general $x$ and whose rank-$k$ members sweep $X$ by their left kernels. Then restriction to $P_0$ is injective on
$$
 T_H\mathcal Y\ \subset\operatorname{Hom}(H,(A^*\otimes B^*)/H)
$$
at general $H$. In fact, let $U$ vanish on $P_0$. Take a general $x$ as above, and a rank-$k$ member $F\in P_0$ with $F^tx=0$. In a deformation of $H$ with tangent $U$, lift $F$ with zero derivative: the derivative initially lies in $H$ and is removable by a frame change. Its rank remains $k$ by openness and the upper-rank condition. Choose a moving left kernel vector with zero derivative at $x$, possible in a rank pivot chart. Along this lift the evaluations of the deformed $H$ have rank at most $f$ by the left-kernel incidence, and the lifted basis of $P_0$ gives a frame of the image with zero derivative (select $f$ independent columns). Hence for each $G\in H$ a representative of $U(G)$ sends $x$ by transpose into $L_x$. By (3), $U(G)=0$ in the quotient. Here one can work on a dense open of the base with constant invariants; for every such $H$, the bound $f$ on the entire rank-$k$ left-kernel incidence follows by closedness of minors from its generic value.

## 3. A split with only one projected mark

Fix a general $x_1\in X$, and put $\alpha=\dim H(x_1)^t x$ for independently general $x\in X$. Then
$$
 d-f\le(q+1)\alpha+\binom{\alpha}{2},\qquad
 K-d+f\ge\frac{q(q+1)}2+\frac{(f-\alpha)(2k+1-f+\alpha)}2. \tag{4}
$$
For the first inequality apply the flag argument to $H(x_1)$ on $X$. At general $x_i$ its evaluation image $L_i'$ has dimension $\alpha$. A member annihilating $x_i$ sends $T_{x_i}$ by transpose into $L_i'$ by differentiation. After $s\ge q+1$ further independent general marks are killed, its entire transposed image is in the intersection of their $L_i'$ since $T_{x_i}$ plus the other $s-1$ marks spans $A$. The intersections drop by at least one at every further step until zero: stabilization for generic tuples would put the intersection in every general $L_x$, impossible since the $y$ in the swept pairs span $B$. Thus the first $q+1$ evaluations cost at most $\alpha$ each, then at most $\alpha-1,\alpha-2,\ldots,0$. The second inequality is expansion. The same argument on $H$ itself gives $K-d\ge q(q+1)/2$.

Let $m_0=k(S-k)$ and $J=(a-1)+q(a-1-q)+f(b-f)$. We claim
$$
 \delta\le J+(f+1)(m_0-d)-\alpha\{f(b-f)+q(a-k)\}. \tag{5}
$$
Indeed, at a second general $x$ choose $\alpha$ rank-$k$ forms from $H(x_1)$ with independent evaluations, extend by $f-\alpha$ further rank-$k$ forms from $H$ to a basis of $L_x$, then add a rank-$k$ member of $H(x)$. Such rank-$k$ members are dense in the respective linear spaces by the sweep. Their span $P_0$ satisfies §2: the incidence of rank-$k$ members with left kernels is irreducible of dimension $f+a-k-1=\dim X$ and has zero-dimensional fiber at $x$ since the evaluation rank there is $f$. Hence it dominates $X$.

Freezing $x_1,T_{x_1},L_{x_1}$ to first order costs at most $J$ parameters. Precisely, adjoin a general left-kernel mark to the family via the irreducible rank-$k$ incidence. The differential to $\mathcal Y$ is onto generically by characteristic zero. The marked point, its projective tangent and the evaluation space have parameter count $J$ (the tangent is an $(a-1-q)$-plane in an $(a-1)$-space), so the kernel of the map to this data projects to a subspace of $T_H\mathcal Y$ of codimension at most $J$. These tangent maps are algebraic on a dense smooth open: equivalently use the differential of the fiberwise left-kernel parametrization, generically onto the tangent of $X$.

For the first $\alpha$ forms use lifts within the moving $H(x_1)$, of constant dimension. Their derivatives lie in
$$
 Z=\{G:G^t x_1=0,\ G^tT_{x_1}\subset L_{x_1}\}
$$
since the mark data are stationary. This has dimension $qb+(a-1-q)f$ and intersection $H(x_1)$ with $H$, so each value of $U$ costs at most $qb+(a-1-q)f-(d-f)$. For the other forms the cost is at most $m_0-d$, since the tangent to the rank-$k$ stratum has dimension $m_0$ and contains $H$ by the upper rank condition. Subtracting the two costs and using injectivity in §2 proves (5).

## 4. Uniform cutoff for the long second axis

Write $u=a-k-1\ge0$. From (1) and $\nu>0$ we obtain
$$
\begin{aligned}
 (K-d)(c-\lambda)
 &<K(S+c-2\lambda)-2kabc/(L+c)\\
 &\le 2K(k-\lambda)-u\{2kbc/(L+c)-2K\}.
\end{aligned} \tag{6}
$$
For the second line use
$L+c-4bc/(L+c)=2(L-b)-(L-c)(1-2b/(L+c))\le2(a-2)$.
Let $B=b/k,\ F=f/k,\ U=(f-\alpha)/k,\ A_0=(a-k)/k,\ D=(K-d)/k^2$.
In either case considered below $B\ge4$. Since $c\ge b+1,\ c/(L+c)>1/3$, (6) implies
$$
 D<1/(3B-2),\qquad A_0<1/k+1/(2B-3-3/k).
$$
Equation (4) gives $U-U^2/2\le D+1/k$; $0\le U\le1$. We use the following rational bounds:
$$
\begin{array}{c|c|c|c|c}
 B\ge B_* &k\ge k_* &D<&A_0<&U<\\ \hline
 9&18&1/25&1/8&1/9\\
 4&64&1/10&1/4&13/100
\end{array}
$$
The first lower bound $k\ge18$ is automatic from $K\ge d>c>b\ge9k$. Each row follows by substitution and monotonicity, and gives $d\ge k(a-k)$, hence $m_0-d\le kb$.

Now (2) gives $\delta/(bk^2)\ge B_* /(1+2B_*)$ by $r\ge abc/(L+c)$, $a\ge k$ and $c\ge b$. On the other hand (5), $J\le a(k+1)+kb$, and the corresponding table bounds $A_*,U_*$ give, with $h=1-1/B_*$,
$$
 \frac{\delta}{bk^2}\le
 \frac{2}{k_*}+\frac{(1+A_*)(1+1/k_*)}{B_* k_*}
 +F-hF(F-U_*)\le
 \frac{2}{k_*}+\frac{(1+A_*)(1+1/k_*)}{B_* k_*}
 +\frac{(1+hU_*)^2}{4h}.
$$
The right side is $<9/19$ in the first row and $<4/9$ in the second. This proves both uniform cutoffs.

## 5. Closing the large-$a$ part by the existing positive band

Assume $a\ge437,\ b\le4a,\ c<L$ independently of any bounded hypothesis. Put $E=ab-r$, $g(t)=t(L-t+1)$. Then $E\ge\lfloor ab/2\rfloor$ and $E\le g(a-1)=(a-1)b$ since $r\ge b$. Choose the greatest $t\le a-1$ with $g(t)\le E$. The function increases up to $a-1$ on integers. We have $t\ge128$ and $t\ge\lfloor7a/24\rfloor$: for the first, $ab/2-128(a+b-129)$ is minimized at $a=b=437$ and is positive; for the second, $g(7a/24)\le ab/2$ follows at $b=a$ from $(7/24)(2-7/24)<1/2$, and the difference only improves with $b$. Integer rounding is harmless.

If $t=a-1$ then $E=g(t)$. Otherwise $E-g(t)\le L-2t-1$. This is $\le2\lfloor t^2/16\rfloor$ since
$$
 (7a/24-1)^2/8-2 > 5a-2(7a/24-1)-3
$$
at $437$ and the difference is increasing thereafter. Thus G9/G12/G14/G17 give full H3 for this band, including the original lattice conclusion.

A bounded obstruction with $a\ge437$ necessarily has $b<4a$ by §4: for $k<64$ use $b<9k\le567$, otherwise use $b<4k$. It is therefore impossible. For $a\le436$, $k\le435$ and the same cutoffs give $b\le1739$, hence $c\le436+1739-3=2172$. The box is only an outer bound. The remaining finite instances of the bounded branch and the general nonbounded case are not settled here.
