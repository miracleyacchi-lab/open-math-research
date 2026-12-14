# A first-order, one-sided pole prescription for rectangular H2

**14 December 2026. Paper proof, not a Lean check.** Target:
[Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2).
For $5\le b<c<2(b-1)$, $r=\lceil3bc/(b+c+1)\rceil$, the target asks for **fixed** $r$ genuine factor triples on the grid $\{0,\ldots,6bc\}$ whose affine Segre tangent sum contains **every** complex tensor of format $(3,b,c)$.

This note supplies a shorter proof of precisely the geometric implication called **unbalanced** in `ResearchVerification/Friedland/RectH2/PaperAssembly.lean`. It does not replace the existing formalization, establish the other gates in Lean, or claim official acceptance. The new point is to prescribe additional left pole matrices **only on the kernel of the first**, then project their right factors modulo the first image. A resolvent realizes a Fourier interpolation map on this smaller space. No secondary path decomposition, unrestricted independent right matrices, or unowned-label budget is needed.

## 1. Local theorem

Over $\mathbb C$, let $A=G+a$, $G,a,D>0$, $B>D$, $C=B-D$. Define
\[
 b=3A+G,\quad q=5A+2G,\quad T=3B+D,\quad p=4B+D,\qquad
 S=qT+p(b+1)-3bT.
\]
Suppose $p\le q$, $S\ge0$ and, for $k=1+\lceil G/a\rceil$,
\[
  a\le G,\qquad ka\le 2G. \tag{1}
\]
There exist $q$ pairs $(x_i,y_i)\in\mathbb C^3\times\mathbb C^b$ and third factors $z_i\in\mathbb C^T$ for the first $p$ labels such that
\[
 \sum_{i=1}^q x_i\otimes y_i\otimes\mathbb C^T+
 \sum_{i=1}^p\big(\mathbb C^3\otimes y_i\otimes z_i+
                 x_i\otimes\mathbb C^b\otimes z_i\big)
 =\mathbb C^3\otimes\mathbb C^b\otimes\mathbb C^T.
\]
In particular, $G\ge3a$ suffices for (1), since $ka<G+2a$. No condition $q-p\ge a$ is required. The projected repair attains rank
\[
 GD+\min(aD,GC)=\min(AD,GB).
\]
The residual dimension is $\max(0,AD-GB)=\max(0,p-S)\le p$.

All transposes below are algebraic, not conjugate. Statements about generic choices use nonzero minors of rational matrices on affine parameter spaces, with all necessary denominators nonzero. Finitely many nonempty such open conditions hold simultaneously: multiply the numerator and denominator polynomials.

## 2. Actual conormal and two moments

Take distinct nonzero scalar nodes $s_i$ for the $q$ labels, using the **same** first $p$ on the right. Write $L=\operatorname{diag}(s_1,\dots,s_q)$ and $R=\operatorname{diag}(s_1,\dots,s_p)$. Choose $P$ with $2A+G$ independent rows and $Q$ with $B$ independent rows, with respectively $q,p$ columns. Let $Y,Z$ be bases of their kernels as column matrices; the rows are the actual factors $y_i,z_i$. Take
\[
 x_i=(1,s_i,s_i^2+\epsilon w(s_i)).
\]
A conormal tensor with slices $F_0,F_1,F_2$ yields $M_j=YF_j Z^t$. Its $p$ shared diagonal entries in each slice vanish, from the first arms. The radial and second arms give at each $(i,l)$ the same equation
$M_0+\xi M_1+(\xi^2+\epsilon w(\xi))M_2=0$
at $\xi=s_i,s_l$. Thus, with $M=M_2$ and $J_w$ the divided-difference array,
\[
 M_1=-LM-MR-\epsilon(J_w\circ M).
\]
On the shared diagonal the identity holds because both slices vanish there. Hence $PM=MQ^t=0$ and $PM_1=M_1Q^t=0$. For $\epsilon\ne0$ these imply the **extra** equation
$P(J_w\circ M)Q^t=0$ by double projection. At $\epsilon=0$ retain this extra equation while the single projections force $PLM=MRQ^t=0$. If this augmented system is injective at zero, a full-column minor persists for some $\epsilon\ne0$ and gives injectivity for the actual conormal. Then $M_1=M_0=0$ and the two full-column matrices recover the zero tensor. Only necessity of these equations is used.

Choose a $q\times A$ matrix $U$ of left weights, and require
\[
 PU=PLU=0,\quad PL^{-1}U=(I,0,0)^t,\quad PL^2 U=(0,I,0)^t,
 \quad \operatorname{rank}[P;PL]=4A+2G. \tag{2}
\]
The row blocks are $A,A,G$ and $P_*$ denotes the last $G$ rows. The stack then has kernel exactly $\operatorname{im}U$.

On the right choose $p\times B$ weights $\beta$ and $p\times D$ weights $\gamma$. Form
\[
 E=[R^{-1}\beta,\ \beta,\ R\beta,\ R^2\beta,\ R^{-1}\gamma],
 \quad Q=\beta^t.
\]
Take $V=[V_-,V_+,V_*]$ to be column blocks 1,4,5 of $E^{-t}$, of widths $B,B,D$. Invertibility of $E$ is possible by disjoint groups of four nodes per $\beta$ column and one per $\gamma$ column. Then $[Q;QR]$ has rank $2B$ and kernel basis $V$. Also $QR^{-1}V=[I,0,0]$ and $QR^2V=[0,I,0]$. Thus at $\epsilon=0$ the remaining matrix is $M=UXV^t$.

For $w_0(s)=s^5-1/s$ the terms surviving the double projection of the divided difference are $s_i^2s_l^2$ and $1/(s_i s_l)$; the others have a power $0$ or $1$ on some side. The resulting map sends $X=[X_-,X_+,X_*]$ to the vertical stack $[X_-;X_+;0]$. Its kernel is the $A\times D$ block $X_*$, now denoted $X$, and its cokernel is the final $G\times B$ block. The actual diagonal on this kernel is
\[
 \operatorname{diag}_p(UXV_*^t)=0. \tag{3}
\]

For distinct nonzero poles $\lambda_j$ away from the nodes, $0\le j\le k$, set
\[
 M_j'=P_*(L-\lambda_j I)^{-1}U,\qquad
 N_j=Q(R-\lambda_j I)^{-1}V_* .
\]
For $w=w_0+\delta((s-\lambda_0)^{-1}+\eta\sum_{j=1}^k(s-\lambda_j)^{-1})$, the induced map from the preceding kernel to the cokernel, up to common sign and factor $\delta$, is
\[
 M_0' X N_0^t+\eta\sum_{j=1}^k M_j' X N_j^t. \tag{4}
\]
This uses the actual divided difference $-1/((x-\lambda)(y-\lambda))$ of a pole.

## 3. Left prescription with the shared rows still free

Prescribe
\[
 M_0'=[I_G\ \ 0],\qquad M_j'[:,G+1:A]=W_j\quad(1\le j\le k),
\]
where $W_j$ are generic $G\times a$ matrices. Do **not** prescribe the other columns of $M_j'$. For generic fixed nodes, poles and $W_j$, these requirements and (2) hold for a nonempty open set of all $q$ rows of $U$.

Indeed the $P_*$ rows must vanish on $L^{-1}U,U,LU,L^2U$ and have given values on the base resolvent of all $U$ plus the remaining $k$ resolvents of the last $a$ columns. This is $5A+ka\le q$ linear conditions per row. Witness independence by partitioning the nodes into $A$ groups of five and $2G$ extra nodes. Give each group its corresponding coordinate row of $U$, and assign $k$ extra nodes to each last coordinate row; unused rows may be zero. On a group with $m=1$ or $m=k+1$ poles the $4+m$ functions
\[
  s^{-1},1,s,s^2,\ (s-\lambda_j)^{-1}\quad(j\text{ assigned})
\]
are independent on those $4+m$ nodes. Multiply a putative relation by $s\prod_j(s-\lambda_j)$ to obtain a polynomial of degree at most $3+m$; its vanishing, the residues and the polynomial coefficients prove independence.

We must also retain the stack rank, not just solve those conditions. On the original five nodes per group use inverse Laurent evaluation at exponents $-1,0,1,2,3$ and select the rows $-1,2$ for the corresponding two upper rows of $P$, zero outside. These and their shifts are independent: in this basis the shift of row $2$ has coefficient $1$ at exponent $1$ and is otherwise supported at exponent $3$; the shift of row $-1$ is nonzero only at exponent $3$, by the nonzero constant of the degree-five nodal polynomial after scaling by $s$. For row $g$ of $P_*$ put ones on its own pair of extra nodes and zeros on the other extras, and solve the four zero moments plus the base resolvent prescription on the five original nodes of each group. The lower rows and their shifts give rank $2G$ on the extra coordinates alone. This witnesses the desired rank for **some** $W_j$, namely their induced values. Solve the previous independent linear equations on a fixed pivot chart, leaving unused entries fixed to their witness values; solve the upper moment equations in the same way. That stack minor remains nonzero as a rational function of $(s,\lambda,U,W)$. Therefore for generic fixed $(s,\lambda,W)$ it is nonzero on a nonempty open set of $U$: take a nonzero coefficient in the $U$ variables after clearing denominators. In particular all shared diagonal-test weights remain available on this open.

## 4. Right quotient: a structured resolvent, not free matrices

Suppose $N_0$ has column rank $D$ and let $\pi$ be any quotient by its image, with $C$ rows. The base of (4) has rank $GD$ and kernel $X=[0;H]$, $H$ of size $a\times D$. Its cokernel is obtained by right multiplication by $\pi^t$. Therefore the first induced map is
\[
 H\longmapsto\sum_{j=1}^k W_j H(\pi N_j)^t. \tag{5}
\]
We prove its attained rank is $\min(aD,GC)$. This property is open, using a pivot of $N_0$ to write $\pi$ rationally.

For an explicit right specialization, use $B$ groups of four nodes with $\beta$ the corresponding coordinate rows, $\gamma=0$, and $D$ singletons $z_l$ with $\gamma$ the corresponding coordinate row and $\beta_{lb}$ freely chosen. Denote the four-node polynomials by $f_b$. Triangular inversion gives
\[
 N(\lambda)_{bl}=
 \beta_{lb}\frac{\lambda f_b(z_l)}{(z_l-\lambda)f_b(\lambda)}.
\]
In detail, the $l$th column of $V_*$ has entry $z_l$ at its singleton, zero at the others, and entry $-s_i\beta_{lb}\mathcal L_i(z_l)$ at a node $i$ of group $b$, for the cubic cardinal polynomial $\mathcal L_i$ there. The interpolation error for $s/(s-\lambda)$ is $\lambda f_b(s)/((s-\lambda)f_b(\lambda))$, proving the formula.

Take $\lambda_0=1$, $\lambda_j=1+t_j$ with distinct nonzero $t_j$, avoiding forbidden coincidences. Let all $z_l$ tend to a common $z_0$ away from the poles. Take $f_b(s)$ proportional to
$(1-\mu_b(s-1))f(s)$ for a common cubic $f$, normalizing to monic. Initially take distinct nonzero $\mu_b$ with $1-\mu_b t_j\ne0$. Arbitrary singleton weights can make $N_0$ any prescribed matrix. At the limit
\[
 N_j=d_j(I-t_j\operatorname{diag}(\mu_b))^{-1}N_0
\]
with scalar $d_j\ne0$ independent of $b,l$. The common roots and coinciding singletons are only used in the **displayed rational formula**, whose denominators stay nonzero. Perturb all roots and singletons to honest distinct nodes; any witnessed nonzero minor persists.

A common invertible change on the $B$ output coordinates permits replacing $\operatorname{diag}(\mu_b)$ by any simple-spectrum invertible matrix $J$ and using $N_0=[I_D;0]$ in that basis. Since such matrices are dense, it suffices to exhibit a minor with
\[
 J=\begin{pmatrix}\operatorname{diag}(\xi_1,\ldots,\xi_D)&0\\ F&0\end{pmatrix},
 \qquad \pi=[0\ I_C].
\]
Here $F$ is arbitrary of size $C\times D$. Indeed perturb $J$ to simple spectrum, diagonalize, choose $N_0$ in the eigenbasis, and then perturb the actual nodes as above. In these coordinates
\[
 \pi N_j=d_j t_j F\operatorname{diag}\big((1-t_j\xi_l)^{-1}\big).
\]
Columnwise input rescaling by $\prod_j(1-t_j\xi_l)$ is invertible. The $k$ polynomials $\prod_{i\ne j}(1-t_i x)$ form a basis of degrees $<k$, by evaluation at $1/t_j$. The $W_j$ are freely prescribed; consequently (5) realizes the rank of
\[
 H\longmapsto\sum_{j=0}^{k-1} U_j H\operatorname{diag}(\xi_l^j) F^t \tag{6}
\]
for arbitrary $G\times a$ matrices $U_j$. The $t_j$ may be chosen to avoid all denominators. This derivation also works if $C>D$, without assuming $F$ has row rank.

### The Fourier rank calculation

For completeness this is the cyclic-band argument of the earlier paper (commit cdf0c916), specialized to (6). If $C\ge D$, choose $F$ injective and use one injective $U_0$. Otherwise take $\xi_l$ the $D$th roots of unity, and $\omega_i$ the $G$th roots of unity. For $a$ exponents $e$ modulo $G$ and $C$ exponents $f$ modulo $D$, choose
\[
 U_j(i,e)=\gamma_j\omega_i^{e+j},\qquad F(f,l)=\xi_l^f.
\]
Use Fourier input coordinates $H(e,l)=D^{-1}\sum_t h(e,t)\xi_l^{-t}$ and Fourier output coordinates in $i$. The resulting shifts are $(e,t)\mapsto(e+j,t-j)$ with weights $\gamma_j$, $0\le j\le k-1$. On each orbit of $(1,-1)$ of length $n=\operatorname{lcm}(G,D)$, the densities of selected inputs and outputs are $\rho=a/G$ and $\tau=C/D$. Choose exponents by the periodic sequences $\lfloor(i+1)\rho\rfloor-\lfloor i\rho\rfloor$ and similarly for $\tau$; any translated or reversed interval of length $l$ then has between the floor and ceiling of $l$ times its density.

If $k\ge n$, keep just shifts $0,\ldots,n-1$ and match the smaller side. Otherwise let $m=k-1$. Put $u=\max(\rho,\tau)$, $v=\min(\rho,\tau)$. Since $mu\ge1$, $\lfloor(l+m)u\rfloor\ge\lceil lv\rceil$. For any subset of the smaller side, unite its forward or backward available intervals of $m+1$ slots. If the union covers the orbit use total counts. Otherwise cut at an omitted point: every component comprises the span of its selected points plus $m$ slots, so the preceding inequality gives Hall's condition. Thus every orbit matches its smaller side.

Shared $\gamma_j$ do not cause determinant cancellation. On a matched square minor minimize lexicographically the sum of lifted displacements and the sum of their squares. Extend the matching periodically to the integers. A crossing $x<x'$ with $y>y'$ can be exchanged periodically, since $x<x'\le y'<y\le x+m$ (use $m=n-1$ when truncated); the sum stays fixed and the squared sum strictly decreases. The minimizer must be increasing. An increasing bijection of the two periodic ordered lists is an integer index shift, uniquely determined by the displacement sum. The unique minimum term survives for $\gamma_j=t^{Vj+j^2}$, $V$ larger than every possible sum of squares, and generic $t$. This proves rank $\min(aD,GC)$ over all orbits. It proves a nonzero rational minor in the actual parameters, so the left and right generic conditions can be imposed together.

## 5. Shared diagonal and the three finite lifts

Let $\mathcal K$ be the kernel in (5). Its dimension is $h=\max(0,aD-GC)\le p$. Embed it by $H\mapsto HV_*^t$ in arrays with $p$ columns. This is injective since $V_*$ has full column rank. Importantly, **neither $\mathcal K$ nor this embedding involves $U$**. The other, uncontrolled columns of $M_j'$ in (4) have not been used.

For each subset $I$ of columns let $f(I)$ be the dimension of the embedded subspace supported on $I$. Simultaneous generic minima exist by maximal ranks of the linear systems defining (5) and the vanishing outside $I$. Permuting the first $p$ nodes and the corresponding right weights leaves every $N_j$ unchanged and permutes the embedded columns. Thus the generic values depend only on cardinality. Sums and intersections of supported subspaces give $f(I)+f(J)\le f(I\cup J)+f(I\cap J)$; the symmetric sequence is convex, hence $f(I)\le |I| h/p\le |I|$.

On this embedded space take the subspaces of its dual consisting of the linear tests on individual columns. Tests from a nonempty set $I$ span dimension $h-f(I^c)\ge h-p+|I|$. Adjoin the same dummy space of dimension $p-h$ to each. There is an independent selection, one from each enlarged space: the linear Hall theorem follows by induction, splitting at a proper nonempty tight subset and passing to its span quotient, or, when none exists, quotienting by an arbitrary nonzero test from one space. Projecting the chosen basis back spans the original dual. These scalar tests are exactly the last $a$ entries of the individual shared rows of $U$ in (3) on $X=[0;H]$. Their nonzero-minor open meets the admissibility open from §3 with the **same** nodes, $W_j$ and right data.

Here is the lifting argument explicitly. If linear maps $B_0,B_1$ have common source and target, and $D_0$ denotes fixed tests, injectivity of $D_0$ on $\{v\in\ker B_0:B_1v\in\operatorname{im} B_0\}$ implies injectivity of $(B_0+tB_1,D_0)$ for some $t\ne0$. Indeed stack the equation $\operatorname{pr}_{\operatorname{coker}B_0} B_1v=0$; it follows at nonzero $t$, and the augmented system is injective at zero. Apply a full-column minor. The same reasoning without tests bounds the kernel dimension for nonzero $t$ by that of the projected kernel at zero.

* First apply this with $t=\eta$ to (4), using (3). The remaining space at zero is exactly $[0;\mathcal K]$. The uncontrolled columns of $M_j'$ multiply the zero upper block there. This proves injectivity with (3) for some finite nonzero $\eta$. The version without tests gives rank at least $GD+\min(aD,GC)$, already the outer bound; the two opens coincide at some choice of $\eta$.
* Fix that value, and apply the same argument with $t=\delta$ to the full moment map of §2. Its projected map is (4), so the augmented moment and diagonal equations are injective for some finite nonzero $\delta$.
* Finally apply the $\epsilon$ argument of §2 at that fixed direction. The resulting actual tangent span is full. No rank claim at a tuple with coincident labels, and no independent choice of the two copies of a shared label, enters the proof.

## 6. Exact interface and scope

The repository's signed definitions in `LocalParameters.lean` give $A=2b-q$, $G=3q-5b$, $B=p-T$, $D=4T-3p$. Its `NarrowChart` and `Unbalanced` hypotheses imply §1, including $G\ge3(A-G)>0$, $B>D>0$ and $S\ge0$. Thus §1 proves the precise paper implication
`NarrowChart b T q p → Unbalanced T p → Witness b T q p`.
It even covers the corresponding **full-owner** branch without splitting the third axis. In the original two-block assembly, local full minors still meet on the common unrestricted first/second-factor space: each pulls back to a nonzero polynomial, so their product is nonzero. A full original $3bc$-row minor has total degree at most $6bc$, so successive univariate root bounds give the prescribed grid before the universal target tensor.

The **other** nonadjacent outside-strip obligation in `DenseSupportWitness.exact_of_remaining_gates` remains separate. This note does not assert a new unconditional Lean endpoint or certify all earlier paper dependencies. The previous secondary-pencil proof remains intact. The shorter prescription is a mathematical refinement of the existing pole chart, not an instruction to replace verified modules.

**References and provenance.** [Friedland, arXiv:0805.3777](https://arxiv.org/abs/0805.3777); the exact Left to Solve statement linked at the top. Repository sources under `Friedland/Workstreams/RECT-SHARED/2026-12-12/`: `castling-exact-repair-and-unequal-floors/PROOF.md` §§1,3 (206ad431), `shared-pole-structured-repair-narrow-strip/PROOF.md` §§1–3 (f1228468), `second-stage-kronecker-extra-label-repair/PROOF.md` (b96e7b69), and `unbalanced-chain-complete-h2-paper/PROOF.md` §§1,5–6. New here: a base pole plus restricted further pole values, and the projected right resolvent realization before any secondary pencils.

**Control.** The companion Python script checks small exact instances over a prime field, directly from distinct-node interpolation, including both shared and unowned labels, and checks the rank of the corresponding original tangent systems. This is a finite check of the formulas, not the argument for arbitrary dimensions.

