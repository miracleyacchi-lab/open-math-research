# A sequential row bound for every p, and exclusion of noncontained rank five

Work in the strict rectangular H3 range $4\le a\le b<c<(a-1)(b-1)$, $S=a+b$, $L=S-2$, $r=\lceil abc/(L+c)\rceil$, $h=r-c$. Use the general point of the irreducible projectivized kernel bundle under putative defect as in the low-rank Gale paper. Thus $r>c$, $p=\dim P$, $P=\langle F_i\rangle$, any $p$ labelled $F_i$ form a basis, and $F_i$ have the same matrix rank $2\le k\le a-1$, with $K=k(L-k)\ge r$. The marked pairs obey $F_i^t x_i=F_i y_i=0$, and $x_i^t P y_i=0$. Dimensions of sums and ranks defined uniformly from distinct labels are independent of the chosen labels, by permutation symmetry and irreducibility on this generic locus.

Let $R_i=\operatorname{row}F_i$ and
$$
 Q_i=R_i+P^t x_i,\quad e=\dim Q_i-k,\qquad
 \ell=\dim P|_{\ker F_i^t\times\ker F_i}.
$$
Then $0\le e\le\ell\le p-1$ and $e\le b-k-1$. Suppose $P$ is **not** contained in the matrix rank $\le k$ variety. Put $d=0$ if $\ell=0$, and $d=\max(1,e)$ otherwise. Then $d\le \min(p-1,b-k-1)$: if $\ell>0$ and $b-k=1$, then $a=b=k+1$ and the restriction is on the two marked lines, where all of $P$ vanishes, a contradiction.

## The all-rank estimate

Set $R(p,k,d)=\sum_{j=d+1}^{p-1}\min(k,j)$. Necessarily
$$
 p[k(S-k)+c-p]-2kr >
 (r-p)\max(1,\ell) +rd +(b-k-d)R(p,k,d). \tag{1}
$$

To see this, choose $F_1,\ldots,F_p$ as actual labelled basis members, each ordinarily costing $m=k(S-k)$ parameters, and choose $x_i$ in the left kernel at each step. Defer all right marks $y_i$. For the first $d+1$ members one may choose all these matrices before any $x_i$. At a step $i\ge d+2$, for every earlier $j$ the space $Q_j$ is already fixed by $F_1,\ldots,F_{i-1}$ and $x_j$. Indeed the images $F_l^t x_j$ modulo $R_j$ span a space of dimension $e$, and by symmetry every $e$ labels other than $j$ give a basis there. Select $u=\min(k,i-1)$ earlier marks. Their rows $x_j^tF_i$ are independent: they span $R_i$ when using all $j\ne i$ since those $x_j$ span the first space, and symmetry gives independence for every such subcollection. Each row must be in its known $Q_j$, costing at least $b-k-e\ge b-k-d$. These savings add: after a change of row coordinates, the $u$ prescribed independent rows vary freely in the open set of independent $u$-tuples in the ambient $b$-space. Fibers of projection from the rank-$k$ matrices have constant dimension $m-ub$ there, by transitivity of column changes. This gives the last summand of (1).

For $e\ge1$, $y_i\in Q_i^\perp$ saves an extra $e=d$ at every label, beyond the cost $2k$ for the own pair. For $e=0,\ell>0$, the same one-unit saving per label is obtained on $x_i$. Indeed for each fixed $i$ some other $F_j$ restricts nontrivially to the complementary block at $F_i$, and by symmetry every other one does. Thus $F_j^t x_i\in R_i$ cuts at least one condition on $\ker F_i^t$. Use $j=2$ for $i=1$ and $j=1$ otherwise; the first two matrices are already chosen together in this case. For $d=0$ no such extra cost is claimed.

For the other $r-p$ matrices choose their coefficients in the basis. A nonzero $(k+1)$-minor on $P$ cuts at least one condition. If $\ell>0$, the differential of the minor equations at each actual member has rank $\ell$, by the complementary block in rank-normalized coordinates. On the locally closed stratum in use this saves at least $\max(1,\ell)$ per coefficient vector, by the tangent-dimension bound. Each further pair can be chosen after its matrix, with the pair savings just proved. The $h$ rows of $\Gamma$ cost $hp$ independent equations; projectivizing subtracts one more. Comparing with the free data dimensions gives (1). All parameter counts use only fiberwise upper bounds on the indicated generic stratum. One may transpose for a second bound.

## Rank five

Take $p=5$, and put
$$
 A=2k+\begin{cases}1&d=0,\\2d&d>0,\end{cases}
 \qquad
 C=(b-k-d)R(5,k,d)-5[k(S-k)-5+d]-5\mathbf 1_{d=0}.
$$
Equation (1), relaxed using $\ell\ge d$, requires
$$
 Ar-5c+C<0. \tag{2}
$$

For $a\ge30$ we already have $r\ge ab/3\ge5S$, $k\ge r/S\ge5$, so even $5[k(S-k)+c-5]-2kr <5kS-(2k-5)r\le0$. For $4\le a<30$ and $b\ge13$, replace $r$ in (2) by its smaller real value $abc/(L+c)$. The result is concave in $c$ on the interval
$$
 b+1\le c\le KL/(ab-K),
$$
where the upper endpoint follows from $r\le K$ and $ab-K=(a-k)(b-k)+2k>0$. The endpoint numerators after multiplication by their positive denominators are
$$
 Aab(b+1)+(C-5(b+1))(L+b+1),\quad
 (AK+C)(ab-K)-5KL .
$$
These are quadratics or lower in $b$. Except for $(a,k,d)=(4,3,0)$, for each $4\le a<30$, $2\le k<a$, $0\le d\le4$, both have nonnegative value, first forward difference and second forward difference at $b_0=\max(13,a,k+d+1)$, as checked by the fixed integer audit below. Newton's forward formula proves nonnegativity for every integer $b\ge b_0$.

### Exceptional endpoint

For $a=4,k=3,d=0$, $\ell=0$ implies $P^t x_i\subset R_i$. Write $U=\dim\sum_i R_i$. The first four $x_i$ are a basis. Their $R_i$ therefore span the union of all row spaces, and successive increments are at most $3,2,1,0$, since $x_i^tF_j$ for $i<j$ give $j-1$ independent vectors in $R_j$ already covered. Thus $U\le6$.

We include the needed special case of the joint support inequality. Choose the joint row support for $U(b-U)$ parameters, and project all $y_i$ to its dual. Among the projected rank-one pairs, take $q$ independent ones spanning the rest; $q\le4U-5$ since the supported annihilator contains $P$. Charge those $q$ original pairs in full and let $H$ be their annihilator in the supported matrix space. For every further pair $(x,y)$, $H^t x$ annihilates $y$, and some rank-three $F\in H$ satisfies $F^t x=0$. If $\dim H^t x=j$, the conditions on $y$ cost $j$. In the rank-$j$ locus of the linear map $H\to\mathbb C^U$, $G\mapsto G^t x$, every tangent vector $\dot x$ must satisfy $F^t\dot x\in H^t x$ by the ordinary rank tangent condition. This costs at least $3-j$ more when $j<3$. Thus every additional pair costs at least three, including when the witness is not unique. Consequently
$$
 3(r-4U+5)\le U(b-U),\qquad 3r\le Ub+12U-U^2-15\le6b+21.
$$
It follows that $c\le(2b+7)(b+2)/(2b-7)$. Here (2) requires $7r-5c-6b-22<0$. At $c=b+1$ the real rank is $\ge2b-1$, giving a lower bound $3b-34$, and at this new upper endpoint the real rank equals $2b+7$, giving $3b-18-385/(2b-7)$. Both are positive for $b\ge13$, so concavity finishes the exception.

### Exact finite remainder

Testing (2) and $K\ge r$ in $4\le a\le b\le12$ leaves 109 distinct triples. The audit below proves the full tangent rank for each over $\mathbb F_{1009}$. At the generated triples of marked vectors the $r$ radial equations have rank $r$, and $W$ is their explicit kernel. The remaining matrix $J$ on $W^c$ has rows testing $F(z_i)y_i$ and $F(z_i)^t x_i$ except the zeroth coordinate on both sides; those coordinates already follow by radial vanishing and $x_{i,0}=y_{i,0}=1$. The measured rank $c(ab-r)$ leaves no tangent annihilator. A full minor of the original integer tangent matrix is therefore nonzero modulo 1009 and also in characteristic zero. This is a finite consequence of the uniform bounds, not a dimension cutoff assumed in the theorem.

Execution result: total 109, maxSeed 2. Together with the separate rank-five contained case this excludes $p=5$; it does not exclude every $p\ge6$.

Reproduce with `node check.js`. The contained branch is proved in [the previous packet](../uniform-gale-rank-four-exclusion/BOUNDED_FIVE.md); see the [combined ledger](LEDGER.md).
