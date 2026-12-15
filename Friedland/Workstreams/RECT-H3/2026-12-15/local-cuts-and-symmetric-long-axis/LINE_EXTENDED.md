# Long pure lifts and exclusion of line contact across the first negative layer

**M.** Suppose $a\ge5$, $b\ge300a$, $1\le d=E-L\le L-3$. Then a generic defect is impossible with $p<c$ and $m=1$, without a lower bound on $d/L$ or a restriction on the projection of the contact line. This includes the line exclusion throughout $7/10\le d/L\le3/4$ since there $c>E$. It uses the contact movement, exact radial kernel and preliminary auxiliary submersion of the pinned sources, and strengthens the sequential incidence of LONG_RADIAL.md. It does not assume that all contacts are lines.

Put $D=d/L$, $H=E-p$, $u=H-m$. Suppose $m=1$ and $p<c$. Then $c/L>ab/(E+1)-1>1.48$ by rounding and the movement inequality gives
$$
 (c-w)u\le r-c-\nu-\sigma<cD
$$
since $r-c=cD+\sigma/L$, $\nu>0$. If $u=0$, all the $J_i$ are the same nonzero line in every $K_i^\perp$, impossible by the normal-sum theorem and its all-$h$ corollary in Friedland/Research/2026-12-04/full-normal-sums-gale-period/PROOF.md ($h=d$ there, $r\ge E$).

As $w\le L-1$, $u\ge3$ would imply $4c\le r+3L-4-\sigma$, hence $r(4L-E)\le(3L-4)E+(4-E)\sigma$. But $E\le2L-3$, $r\ge3L-12$ by $(a-5)(b-5)\ge0$, and $(3L-12)(2L+3)>(3L-4)(2L-3)$ since $L>24$. Thus $u=1,2$. If $D\le.51$ then $c/L>2.28$ gives $u<1$; if $D\le.80$ then $c/L>1.75$ gives $u<2$. These estimates use $ab/L\ge5/1.004$. In particular either $H=2,D>.51$ or $H=3,D>.80$. Set $t=H+4$, so $t=6,7$. Then
$$
 ts\ge t(d-u)>H(E-H)=Hp,
$$
using $s=d-u+j$ and respectively $4d>2L+2$ or $4d>3L+5$.

## Independence of selected lifts

Take nonzero generators $\beta_i$ of the $J_i$. We show that at $t$ labels their lifts $X_i$ to actual pair tangents are independent modulo the selected radials. For $t<a$ this is the selected-line lemma of DUAL_SUBMERSION.md. If all first velocities are nonzero the long-selection proof of LONG_RADIAL.md applies since $2t<b$ and $r-t\ge b$. Otherwise by symmetry all velocities are pure second. Write $L_i'=\langle R_i,X_i\rangle=x_i\otimes V_i$ with $\dim V_i=2$.

Suppose $k\le t$ is the least size at which these planes fail directness; necessarily $k>a$ by first-mark independence. The dimension of a sum depends only on its size and has nonincreasing increments by submodularity. The $k$-th increment is one, not zero, since the full span contains $r$ independent radials. Likewise each subsequent increment through $2k$ is one. For a fixed $i$, the intersection of $L_i'$ with any sum of $k-1$ other planes is a line, and it is the same line for every such choice: intersect with the span of the union of two choices, whose intersection with $L_i'$ still has dimension one. This line is nonradial, since otherwise by symmetry all outside radials belong to the fixed sum. Write it $x_i\otimes v_i$ projectively. Every $k$-set has a relation among these lines, and every $k-1$ are independent. Thus the space $D_0$ they span has dimension $k-1$. Its image in the radial quotient is contained in $\sum J_i$, of dimension $H$.

Put $V=\langle v_i\rangle$, $\rho=\dim V$. We have $\rho\le k-a\le2$: otherwise choose $k$ labels, fix one, and choose a first covector killing $a-1$ of the others but not it. The remaining $k-a$ second vectors together with the fixed one would be independent (any $\rho$ are, by symmetry), contradicting the relation with all coefficients nonzero. Since $H\le3$ and $a\ge5$, the space $\mathcal R\cap(\mathbb C^a\otimes V)$ has dimension at least $k-1-H\ge\rho$ via $D_0$.

Take a generic $\rho$-plane of radial coefficient rows mapping there. Every $\rho$ columns are independent by symmetry on the irreducible Grassmann bundle: all lines above were defined equivariantly. The equations that these $\rho$ sums vanish modulo $\mathbb C^a\otimes V$ have surjective differential by the auxiliary submersion (3) of DUAL_SUBMERSION.md for $e=\rho\le2$, $R=r$, $K\ge a-2$. Indeed $(a-3)(b+3)\le r$, and $r\ge(a-2.01)b$ gives $2(a-2)(r-1)>2ab+r$. Passing to a Grassmann chart does not change the differential image since row operations differentiate to zero modulo this space. Beyond the generic pair marks only $\rho(b-\rho)$ parameters for $V$ and $\rho(r-\rho)$ for the coefficient plane are needed. Dominance therefore forces $\rho(ab-a\rho)\le\rho(b-\rho)+\rho(r-\rho)$, i.e. $E\le b+(a-2)\rho$, contradicting $D>.51$. This proves selected independence.

## Compression and sequential incidence

Since $ts>Hp$, take a generic nonzero relation $\sum_{i=1}^t G_i\otimes\beta_i=0$ with $G_i\in P_i$. The exact radial kernel gives $\sum_{i=1}^tG_i\otimes X_i=\sum_j G'_j\otimes R_j$, with each outside coefficient in $P_j$. The selected independence gives at least one nonzero outside coefficient, hence all are nonzero by symmetry. They span an $e$-space with $1\le e\le t-H=4$: the selected $\beta_i$ have rank $H$ by symmetry, so impose $H$ independent relations on the list of $G_i$, and every $G'_j$ belongs to their span. Equivariance here uses a general point in the relation kernel bundle and symmetry of outside labels as in LONG_RADIAL.md.

Write $R=r-t$ for the number of outside labels and $F:\mathbb C^e\to W$ for a basis map of the outside coefficient space. Reindex outside marks $1,\ldots,R$. Each $G'_i=F(v_i)$ has rank at least $a-2$ by the generic radial incidence of DUAL_SUBMERSION.md, since $(a-3)(b+3)\le R$. Let $C(x)v=F(v)^t x$, $W_i=\operatorname{im}C(x_i)$ of dimension $f$ (a local symbol), and $z=\dim(W_i+\operatorname{row}G'_i)-f$. These are uniform, $0\le f\le e-1\le3$ since $v_i\ne0$ lies in the kernel, $0\le z\le a-1$.

Put $m_j=\min(j-1,a-2)$, $M=\sum_{j=1}^a m_j=a(a-1)/2-1$ and $M_z=\sum_{j=1}^a(m_j-z)_+\ge(a-z)(a-z-1)/2-1$. We claim
$$
 M_z(b-f-z)+(R-a)z\le (ab-R)f+af(e-f)+Mf. \tag{*}
$$
Choose the first $a$ first vectors as a basis. Choose their spaces $W_j$ sequentially. There are $m_j$ independent vectors $(G'_j)^t x_i$ in respective previous $W_i$ for $i<j$: outside marks other than $j$ span, so some such subset is independent, and any works by symmetry fixing $j$. Their span meets $W_j$ in dimension at least $l_j=(m_j-z)_+$. For an upper parameter count choose those vectors using $m_j f$ parameters; if $l_j>0$ choose an $l_j$-plane in their span using $l_j z$ parameters and then an $f$-plane through it using $(f-l_j)(b-f)$. If $l_j>f$ the witness is already impossible. Thus the cost, including $l_j=0$, is at most $f(b-f)+m_j f-l_j(b-f-z)$.

Only $W_j$ are retained, not enlarged row-support spaces. Add $ef$ per basis label to choose $C(x_j)$ into $W_j$, determining $F$. For fixed $F$ each further first mark costs codimension at least $z$: on the rank-$f$ stratum the tangent condition is $(G'_i)^t\dot x_i\in W_i$ by applying the kernel-to-image rule to $v_i$. This bounds local dimension without charging a choice of $v_i$; it is a necessary condition on the tangent space of the rank locus itself. Every second mark costs $f$ by orthogonality to $W_i$. Thus dominance over the outside pairs gives $Rf+(R-a)z\le a[f(b-f)+ef]+Mf-M_z(b-f-z)$, proving (*).

But $b-f-z\ge .99b$, $R-a\ge(a-2.02)b$, and $ab-R\le2.02b$. Thus the left side divided by $b$ is at least
$$
 .99M_z+(a-2.02)z
 \ge .99M+z(.495(z+1)-2.02)\ge .99M-1.2 .
$$
The right side divided by $b$ is at most $3(2.02)+4/300+a/200<6.1+a/200$, strictly smaller for every $a\ge5$. This contradiction completes the line exclusion.

**O.** This does not exclude $m\ge2$ in general or $p=c$ outside the automatic $c>E$ region.
