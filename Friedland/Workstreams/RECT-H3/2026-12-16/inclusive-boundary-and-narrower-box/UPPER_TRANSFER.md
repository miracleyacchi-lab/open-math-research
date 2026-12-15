# Upper first-layer strip by Gale-valued scalar transfers

**M.** Put $L=a+b-2,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R,\ h=E-L,\ H=R-c,\ \sigma=RL-cE$. In the strict H3 range $4\le a\le b<c<(a-1)(b-1)$, the actual critical tangent rank is $abc$ and the H3 integer-grid witness follows if
$$
 a\ge5,\qquad h\ge a-2,\qquad k=\lfloor E/a\rfloor\ge4a,\qquad n_0=k-h\ge a+1. \tag{A}
$$
In particular $b\ge4a^2,\ h\ge a-2,\ b-(a-1)h\ge a^2+2$ suffice. The construction is independent of rank divisibility, critical slack, and parity. Together with the archived fixed-$h$ results this treats all fixed $a\ge5$ and sufficiently large $b$ throughout the indicated strip down to $h=0$. For every fixed $\epsilon>0$, this includes $c/b\ge a-2+\epsilon$ eventually: $E=abL/(c+L)+O(1)$ gives $h/b\le a/(a-1+\epsilon)-1+o(1)<1/(a-1)$. The bounded-width edge at $h=b/(a-1)+O_a(1)$ is not inferred from (A).

**Dependencies.** In Friedland/Workstreams/RECT-H3 at 29adc3857cf25b8121ca37d8fbc577e4998906bb use 2026-12-16/affine-fiber-and-split-global-ranks/SPLIT_GLOBAL.md §2 (genuine differences) and 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §1 (G49A coefficient extraction and exact polynomial-bin interpolation). The previously proved small $h$ and fixed-$h$ gates are only for the corollary; see 2026-12-15/normal-eight-nine-and-coupled-cauchy-modules and predecessor entries of PROOF_TRACE. The proof below uses the same polynomial idea as the cubic-root local calculation but does not need its more economical exponent bound.

## 1. One common pencil and the true local nullspaces

Choose $a$ positive integers $K_j=h+n_j$ summing to $E$; the choices used below have $n_0\le n_j\le n_0+a-1$ (the subscript on the scalar $n_0$ in (A) denotes the minimum, not a designated owner's value). Set $M_i=b-K_i$ and take one nominal partial destination $j=\pi(i)\ne i$ per owner, with $\pi$ a permutation. All other targets $F_i=\{f:f\ne i,j\}$ are called full. At a given owner abbreviate $M=M_i,\ K=K_j,\ n=K-h$, and $\ell=M-H$. Our eventual choices give $0<H<\min M_i$. Use the common ambient middle space
$$
 B=\mathbf C^2\oplus
 \{(B_j,C_j)_j:B_j\in\mathbf C^h,\ C_j\in\mathbf C^{n_j-1},\ \sum_j B_j=0\}.
$$
Its dimension is $2+\sum_j(K_j-1)-h=b$. The quotient $P_j:B\to V_j=\mathbf C\oplus\mathbf C^h\oplus\mathbf C^{n_j-1}$ uses a nonzero linear functional on the pencil $\mathbf C^2$ and the $j$-th tails; the $a$ pencil functionals have distinct kernels. Owner $i$ has a basis $y_1,\dots,y_M$ of $\ker P_i$, normalized so the pencil component is one fixed nonzero vector on its line. Rescale the first coordinate at every $f\ne i$ to write
$$Y_{f,u}=P_f y_u=(1,B_{f,u},C_{f,u}),\qquad \sum_{f\ne i} B_{f,u}=0.$$
These rescalings are fixed nonzero constants depending on $(i,f)$ and are undone before adding different owners' outputs. They do not change tail coordinates.

With third labels $z_u$ and first labels $e_i+\delta v_u$ at owner $i$, use the limiting C-arms, B-arms, ordinary cross rows, and the genuine differences in SPLIT_GLOBAL §2. In the conormal description a global solution consists of maps $X_f:\mathbf C^c\to V_f^*$, with values $x_{f,u}=X_f z_u$ on each of the $R$ labels (coordinates in the dual convention just described). At a label of owner $i$ the equations are
$$
 x_{i,u}=0,\qquad x_{f,u}(Y_{f,u})=0\quad(f\ne i),\qquad
 \sum_{f\ne i}(v_{t,f}-v_{u,f})x_{f,u}(Y_{f,t})=0\quad(t\ne u).
$$
The index $t$ is another label of the SAME owner. This comes from actual tangent rows at nonzero $\delta$ by taking differences and dividing by $\delta$ before the limit. A zero conormal for these tests suffices.

Choose all third labels with column matrix of rank $c$, and let $\Gamma$ be an $H$ by $R$ matrix whose rows span its kernel. Its columns are $\gamma_u$; a block $\Gamma_i$ belongs to owner $i$. The sole remaining compatibility test on local values is
$$
                  \sum_u x_{f,u}\otimes\gamma_u=0\quad\text{for each }f. \tag{1}
$$
Here and below original first-coordinate scales are restored in this sum. The matrix $\Gamma$ may be any rank-$H$ matrix since the third factors are free, in particular its owner blocks are independently arbitrary of rank $H$. The dimension identity is $EH-Rh=\sigma$. We prove actual injectivity of (1), not just its nonnegative excess.

### Local normal form

At owner $i$ take $v_{u,f}=\lambda_f t_u$ for $f\in F_i$, with nonzero scalar $\lambda_f$ common within that owner, distinct nonzero $t_u$, and $v_{u,j}=v_u$. Put $D_{ut}=(v_t-v_u)/(t_t-t_u)$ with arbitrary diagonal. Stack the ones row and all tail rows of the full receivers. They are independent, since adding $C_j$ rows gives a basis of the label row space: these are precisely the free coordinates in $\ker P_i$, with $B_j$ determined by the relation. Write $W$ for the kernel of the stack, of dimension $n-1$. For any given nominal $x_u=x_{j,u}$ with $x_u(Y_{j,u})=0$, define the length-$M$ row
$$
 l_u(t)=D_{ut}x_u(Y_{j,t}).
$$
It has zero entry at $t=u$. Substituting the full ordinary equations and dividing the differences by $t_t-t_u$, the full tail values $\bar x_{f,u}$ are determined uniquely by
$$
 l_u(t)+\sum_{f\in F_i}\lambda_f\bar x_{f,u}
     \big((B_{f,t},C_{f,t})-(B_{f,u},C_{f,u})\big)=0. \tag{2}
$$
Existence is equivalent to $l_u W=0$. Thus nominal values satisfy exactly $n$ local tests: ordinary and the $n-1$ genuine divided-difference rows. They have rank $n$ per label generically (choose $v_u=t_u$; $C_j|W$ is an isomorphism and the ordinary first coordinate is 1). The local solution space per label has dimension $h$. The full first coordinates are given by the full ordinary equations.

The freely usable data at one owner are therefore $W\subset\ker\mathbf1$, $\dim W=n-1$, a nominal array $Y_j=(\mathbf1;B_j;C_j)$ with $B_j W=0$, $\mathbf1$ and $B_j$ independent, $C_j|W$ invertible. Conversely any such data are realized: choose full tail rows and $\mathbf1$ as a basis of $\operatorname{Ann} W$ with $B$-row sums $-B_j$ in each of the $h$ directions. This is possible by extending $\mathbf1,B_j$ to a basis and using arbitrary independent contrasts within each group of rows with given sum. Then the free coordinate rows of the source form a basis as required. All these choices are independent from owner to owner in the SAME fixed $B$ and pencil. There is no simultaneous-generic-quotient assumption.

## 2. Local interpolation, including incoming and outgoing line tests

At a nominal target let $C_{\rm nom}$ be the map sending its $Mh$ local variables to $\sum_{u\text{ in owner }i}x_u\otimes\gamma_u$. Put
$$ \delta_j=KH-Mh=nM-K\ell. $$
The following statements are simultaneous nonempty open conditions within each indicated owner's local data. In them a tail direction means a dual basis vector in the $h$-block, not the first coordinate.

1. $C_{\rm nom}$ has the lesser of domain and codomain dimensions.
2. At a surplus target, $\delta_j\ge0$, let $Q_j$ be the cokernel of $C_{\rm nom}$. For each specified set of $t$ distinct tail directions spanning $A_t$, the map
$$
                         A_t\otimes\mathbf C^H\longrightarrow Q_j
$$
has rank $\min(tH,\delta_j)$, subject to the exponent budget below.
3. At a deficient target, $0<\Delta_j=-\delta_j\le H$, there is one additional vector $w_*\in\ker\mathbf1$, independent modulo $W$, such that
$$
 \ker C_{\rm nom}\longrightarrow\mathbf C^H,\qquad
              (x_u)\longmapsto\sum_u\gamma_u\, l_u w_* \tag{3}
$$
is injective. We may arrange $B_j w_*$ to be any specified coordinate unit vector by a change in the $h$ coordinates.

### Polynomial details

The equations $C_{\rm nom}=0$ allow exactly $\ell$ free evaluations per middle coordinate: use a basis matrix $Z$ of $\ker\Gamma_i$, an $M$ by $\ell$ matrix. Thus the usual normalized test in middle dimension $K$, third length $\ell$ applies. Conversely a generic such $Z$ is obtained this way. Similarly projection of the compatibility equations modulo $A_t\otimes\mathbf C^H$ leaves $t$ middle coordinates free independently at every label and the remaining $K-t$ still with $\ell$ evaluations.

We use G49A §1.2 in the following form. For $N$ vector polynomials on $K'$ columns, $N\le K'$, the test on $M$ labels with common third marks of length $\ell<M$ attains rank $\min(NM,K'\ell)$ by laying out $K'$ length-$\ell$ columns, taking consecutive bins of length $m'=\min(M,\lceil K'\ell/N\rceil)$ until covered or $N$ bins used. Each nonempty bin uses one polynomial with coefficients its incident columns, in order, as successive powers starting with degree zero. Unused bins can be zero. Choose the slopes and third marks by the cyclic matrix-polynomial construction there. The first coefficient of the first bin is a column occurring nowhere else since $m'\ge\ell$. Every width is at most $U=\lceil K'/N\rceil+1$ by the length bound. Thus the first bin can always be the ordinary polynomial with first coordinate exactly 1.

Recall $P_s$ and coefficient extractors $\omega_a$ on all $M$ slopes as in G49A §1.1. They satisfy $\sum_t\omega_{a,t}t_t^l P_s(t_t)=1_{s+l=a}$ for $0\le l\le a$. Allocate one exponent block of width $U$ to each bin, including any extra designated bins below. The ordinary polynomial occupies the initial block, derivatives occupy later blocks ending at marker $a$. With $v(x)=x^U$, a marker $\omega_a$ gives exactly the $U$ coefficients in its own block, in ascending powers, by that identity. Multiply derivative blocks by a common small parameter and divide their tests by it; the ordinary polynomial survives unchanged in the limit. The first coordinate remains exactly 1 before the limit. Extra zero bins pose no problem since rank is tested by a minor.

For assertion 1 take $N=n,\ K'=K$, cost $nU$. For assertion 2 take $N=n-t,\ K'=K-t$, and in addition give each of the $t$ designated free coordinates a private derivative bin with that unit vector as its constant polynomial, all other coefficients zero. Total cost $nU$ with $U=\lceil(K-t)/(n-t)\rceil+1$ and $t<n$. All $t$ free-coordinate rows annihilate every marker since $U\ge2$ and the constant coefficients use the FIRST, not final, positions of their blocks. Their equations pivot the $tM$ free evaluations. The other bins give rank $\min((n-t)M,(K-t)\ell)$. Hence the projected compatibility map has rank $\min(Mh,(K-t)H)$, giving assertion 2 by subtraction together with assertion 1. To realize canonical $B$ rows, perturb in the space where the $t$ designated rows annihilate $W$; these rows and ones may be made independent and all other rows may have generic rank on $W$. More precisely the entire array may be made rank $K$ and its restriction to $W$ rank $n-1$; enough columns exist. Among the remaining rows choose by a basis change $h-t$ independent additional combinations annihilating $W$, and complete by $n-1$ rows giving an isomorphism there. This change leaves the designated free-coordinate directions fixed and the first row unchanged. For assertion 1 take $t=0$. The admissible arrays and planes form an irreducible open of a vector bundle over a Grassmannian, so all finite subset tests hold simultaneously. If $t$ exceeds the number needed to reach $\delta_j$, testing a subset already surjecting suffices.

For assertion 3, vanishing of (3) is equivalent to the existence of one extra length-$\ell$ unknown with evaluations $l_u w_*$ at the $M$ labels. We must fill $K'=K+1$ columns with $N=n+1$ bins. This is the saturated case since $(n+1)M-(K+1)\ell=H-\Delta_j\ge0$. As $nM<K\ell$, all bins are used and the final one has length $>\ell$. Put the extra coordinate as its last coefficient, of degree $\alpha<U$; it is unshared. The following rational velocity makes this precise even with an arbitrarily long last bin. Set
$$
 P(x)=x^U+1,\qquad Q(x)=x^\alpha,\qquad v(x)=P(x)/Q(x).
$$
For every marker $a$ use $w_{a,t}=Q(t_t)\omega_{a,t}$, still independent in the ones kernel, and multiply the test at $u$ by $Q(t_u)$. The coefficient window is now changed by the invertible matrix of
$$
 \frac{P(y)Q(x)-P(x)Q(y)}{y-x}
 =(xy)^\alpha\sum_{l=0}^{U-\alpha-1}y^{U-\alpha-1-l}x^l
    -\sum_{l=0}^{\alpha-1}y^{\alpha-1-l}x^l .
$$
It has two signed reverse-identity blocks, so every bin polynomial of degree $<U$ is still available. Use $w_*$ for the last marker, $W$ the span of the earlier derivative markers. The synthetic extra unknown now occurs only at that last bin, with exactly the monomial $Q(t_u)$ up to sign; rescale the extra unknown with the common derivative-block parameter. This realizes the ideal full-column-rank test with no artificial tangent row: the new variable encodes precisely vanishing of (3). Cost $(n+1)U$ with $U=\lceil(K+1)/(n+1)\rceil+1$. As before perturb the unconstrained array with first row 1 for full rank and maximal restriction, also maximal rank on $W+\langle w_*\rangle$. This makes the $h$ independent tail combinations killing $W$ evaluate nontrivially on $w_*$. Choose their basis to prescribe $B_jw_*$ as stated; the nominal test and (3) are invariant under the corresponding coordinate change. All arguments use nonzero minor opens. No diagnostic row is counted as a true row.

## 3. Genuine scalar transfer to several sinks simultaneously

For each deficient target $j$ (source $i$), choose a nonempty set of surplus receivers $S\subset F_i$ and one tail direction $a_*$ among the $h$ coordinates. We realize the following limiting compatibility system after invertible coordinate changes:
- Each target retains its own $C_{\rm nom}$.
- Every deficient target contributes its map in (3), now defined on its full local space, along direction $a_*$ at **every** sink in $S$, multiplied by individually arbitrary nonzero scalar constants.
- There are no other cross terms.

In particular the transfer copies the same vector, not independent choices of contributions at the different sinks. We will use only that statement.

For a source of a surplus or neutral target simply take its full velocities $\lambda_f=\eta^{-1}$ in (2) and its ordinary data fixed. Its non-nominal components tend to zero as $\eta\to0$. For a deficient target use the assertion 3 data and write $B_{j,a_*}^*$ for the chosen row with value one on $w_*$. Physically scale this row by $\eta$ in the nominal $Y_j$, keeping the other nominal rows fixed. Describe nominal dual variables in the unscaled coordinates (the physical $a_*$ dual entry is multiplied by $\eta^{-1}$). Then $l_u$ and its constraints remain exactly unchanged. At target $j$ multiply the corresponding compatibility coordinate by $\eta$ to restore the nominal map. No incoming transfer is planned there.

Here are the full rows realizing this scaling and the simultaneous transfers. Put $A'=\operatorname{Ann}(W+\langle w_*\rangle)$. The ones row and the $h-1$ other nominal $B$ rows are independent in $A'$. For every direction other than $a_*$ allocate full $B$ rows with their prescribed sum as in §1, using free contrasts in $A'$; allocate the private $C_f$ rows there too. The remaining rows are the single special row at each $f\in F_i$. Write $T'=F_i\setminus S$. If $T'$ is nonempty reserve one independent vector $s'\in A'$, and otherwise put $s'=0$. Choose
$$
 \begin{aligned}
 B_{f,a_*}&=\sqrt\eta\, r_f+
        \eta(-B_{j,a_*}^*+s')/|S| && (f\in S),\\
 B_{f,a_*}&=r'_f-\eta s'/|T'| &&(f\in T').
 \end{aligned}
$$
Within each nonempty set the contrast vectors sum to zero with all but one independent, in $A'$. More precisely the ones row, all nonspecial full rows, the two independent families of contrasts and $s'$ when used form a basis of $A'$, obtained by free basis extension. The count is one less than the full stack rank. Indeed the special rows use $|F_i|-1$ of those positions in $A'$ and the remaining position of $\operatorname{Ann}W$ comes from $B_{j,a_*}^*$, which is not in $A'$. Thus for each nonzero $\eta$ the stack has kernel $W$ and the required row sums. Together with $C_j$ this gives a genuine independent owner basis. In particular the degenerating coordinates do not impose an extra linear dependence at nonzero parameters.

To read (2), expand $l_u$ in the full stack, including the ones row. All nonspecial coefficients remain bounded: use the fixed basis just described together with $B_{j,a_*}^*$ and then change coordinates only in the special part. The special coefficients on $S$ have mean $-(l_u w_*)/\eta$, by evaluating on $w_*$. Their deviations from that mean are $O(\eta^{-1/2})$ from the contrasts. Those on $T'$ are $O(\eta^{-1})$, using its contrasts and $s'$. Take $\lambda_f=\eta^{-1}/\mu_f$ for $f\in S$, with arbitrary nonzero $\mu_f$, and $\lambda_f=\eta^{-2}$ for $f\in T'$. Equation (2) says the tail values are the negatives of the expansion coefficients divided by $\lambda_f$. The only nonzero limiting terms are $\mu_f l_u w_*$ in the stated directions. The full first coordinate tends to zero as well: on $S$ its potentially relevant special middle entry tends to zero, and elsewhere all tail values vanish with bounded middle entries. Hence these are genuine transfers. No $O(\eta^{-1})$ leakage has been discarded at a target requiring it.

Since the nominal tests are fixed after these variable changes, use bases of their per-label nullspaces and take this limit in the compatibility matrix (1). Injectivity of the limiting matrix implies generic injectivity for nonzero $\eta$ by minors (one can use $\sqrt\eta$ as parameter), and then full original tangent rank by the earlier $\delta$-limit.

### Linear placement rules

On a deficient target's nominal kernel the map (3) is injective, so the transferable space has dimension $\Delta_j$. It can be rotated to an arbitrary $\Delta_j$-plane of $\mathbf C^H$ by left multiplication of its own block $\Gamma_i$ by $\mathrm{GL}(H)$. This does not change its nominal kernel or any other owner's block. The rotations at separate deficient targets are independent, since $\pi$ is a permutation. A surplus sink can likewise rotate all its incoming arguments by one common $\mathrm{GL}(H)$ by changing its own Gale block (and identifying its cokernel accordingly); no independent rotations of two incoming arguments at the same sink are presumed.

At a sink with distinct incoming directions, assertion 2 implies that generic subspaces of dimensions $d_1,\ldots,d_u\le H$ in those separate lines tensored with $\mathbf C^H$ give total rank $\min(\delta_j,\sum d_l)$ in its cokernel. Indeed for full spaces every subset of $t$ has rank $\min(tH,\delta_j)$. If the sum of demands is at most $\delta_j$, replace each line by its demanded number of copies and use the linear independent-representatives lemma: every sublist spans at least its length, so one can choose independent representatives. For completeness, a proper nonempty tight sublist is solved first and quotienting by its span preserves the inequalities for the rest; if none is tight, choose any nonzero vector from one member and quotient by it, losing at most one dimension in every remaining sublist. Induct from the one-member case. If total demand exceeds $\delta_j$, shrink it to equality first. This proves the generic rank claim by a nonzero minor, including a single line with partial remaining demand.

## 4. Exact integer routing, including zero slack

Write $E=ak+e$, $0\le e<a$, $m=b-k$, and
$$
 \Delta=mh-kH=\frac{(H+h)e-\sigma}{a}.
$$
In the following, indices on owners and targets are $0,\ldots,a-1$. Under (A),
$$
 m=(a-1)n_0+(a-2)h-(a-2)+e,\qquad
 (a-2)h\le H\le (a-1)h+\sigma/E,\qquad 0<H<m-e.
$$
Indeed $R/E\ge a-2$ is equivalent to $b-(a-1)h\ge(a-1)(a-2)$, implied by (A), and $R/E<a-1$ since $E>b$. Use $EH=Rh+\sigma$. Also $H\le mh/k+\sigma/E$, $\sigma/E<a$ since $\sigma<L+c<ab$ and $E>b$. Hence $m-e-H\ge mn_0/k-e-\sigma/E>0$, using $m\ge(a-2)k$. In particular $\Delta\le eh$, as $H-(a-1)h\le\sigma/E$ and $e<E$.

**Case I: $\Delta\le H$.** Put $K_0=k+e$ and $K_g=k$ elsewhere. Use $\pi(i)=i+1\bmod a$. The surpluses $\delta_j$ at $0,1$ are respectively
$$
 D_0=eH-\Delta,\qquad D_1=eh-\Delta.
$$
All other targets have surplus $-\Delta$. If $\Delta\le0$ no transfers are needed. If $\Delta>0$ then $e>0$, $D_0,D_1\ge0$, and each of the $a-2$ deficient targets transfers to $0$ along a different tail direction, possible by $h\ge a-2$. The last one (target $a-1$, owner $a-2$) also transfers to $1$ if needed. Both sinks are available as full receivers at that owner; all the other donors can reach $0$.

The first $a-3$ deficient spaces fit injectively at $0$: $D_0\ge(a-3)\Delta$ since $(a-2)\Delta\le (a-2)e(H+h)/a\le eH$. The sink rank rule makes this injective and simultaneously gives maximal rank on all $a-2$ incoming spaces. Its joint kernel thus has dimension $[(a-2)\Delta-D_0]_+\le D_1$ by total slack $\sigma$, and projects injectively to the last deficient space. The copy into $1$ of this remaining subspace is injective in the cokernel of $1$ after rotating the independent block of sink $1$, by assertion 2 for one line. This proves injectivity; it does not assume that the two copies of the last space are independent choices.

**Case II: $\Delta>H$.** This forces $e=a-1$, since $H\ge(a-2)h$ and $\Delta\le e(H+h)/a$. Put $K_0=k$ and $K_g=k+1$ otherwise. Exchange $0,1$ by $\pi$ and cycle the remaining $a-2$ indices among themselves. The deficits at $0,1$ are
$$
 x=\Delta-h,\qquad y=\Delta-H,
$$
and all other targets have surplus $D=H+h-\Delta=h-y$. Here $0<y\le h/a$ and $0<x\le H$, by the same bounds; in particular $y\le D$. The owner for each deficient target is the other of $0,1$, so **every** surplus target is available. Send the $x$-space to every sink and the $y$-space only to the last, using two distinct directions there. At the first $a-3$ sinks successively remove $\min(D,\text{remaining dimension})$ from the $x$-space by rotating each sink block independently. At the last sink the remaining dimension plus $y$ is at most $D$, since $x+y\le(a-2)D$. Rotate that sink for injectivity on the remaining $x$-space in its first direction. The second direction surjects onto its cokernel of dimension $D$ by assertion 2 and $D\le H$; rotate the still free $y$-source block for independence modulo the first images. This uses no genericity assumption between two coupled projections.

### Budget check for §2

Every owner used here has
$$
 M\ge m-e=(a-1)n_0+(a-2)h-(a-2)\ge3(n_0+a)+2h.
$$
The last inequality is $(a-4)k\ge4a-2$ from (A). At the high sink in case I it suffices to test $t\le e$ because $D_0\le eH$ when transfers are needed. There $n=n_0+e$. At the other sink and at all case II sinks $t\le1$ suffices since the case II proof uses only one-line surjections. Thus $n/(n-t)\le2$, $n-t\ge1$, and the first two tests cost at most
$$ n(\lceil (K-t)/(n-t)\rceil+1)\le3n+2h.$$
The third costs at most $3(n+1)+h$. With $n\le n_0+a-1$ all fit. Every sheet of local data used above is independently realized in the fixed common pencil, with its full rows chosen by the displayed basis extensions. All required compatibility maps have now been handled.

The zero conormal implies full actual tangent rank $abc$ by the genuine normalized difference and minor limits. A nonzero full minor of the literal polynomial tangent matrix has the official integer-grid specialization by the archived degree/grid argument (each entry is a product of two coordinate variables, and the univariate root bound iterates). This is a mathematical proof under (A), not a finite experiment and not an unrestricted H3 proof.
