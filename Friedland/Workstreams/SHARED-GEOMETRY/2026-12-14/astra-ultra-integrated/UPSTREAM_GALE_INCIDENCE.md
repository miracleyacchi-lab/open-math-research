# A many-source incidence test for the generic rank of complex 3-tensors

2026-12-14. **Paper proof, not a complete proof of the conjecture and not a Lean verification.** The test and its corollary concern the original tangent spaces; they are not tests on independently general normal planes. No claim of literature priority.

## Target and status

Write $S=a+b-2$. [Friedland, Conjecture 5.1](https://arxiv.org/pdf/0805.3777#page=12) asks for generic complex rank $\lceil abc/(S+c)\rceil$ when
$3\le a\le b\le c\le(a-1)(b-1)$, excluding $(3,2p+1,2p+1)$. At the upper boundary the answer is $c+1$ by (5.11), Corollary 6.4. The excluded formats have one more than the parameter-count ceiling by (5.4). Conjecture 5.2 asks for more ranks of secant Jacobians.

[BFZ, Lemma 4.11 and Conjecture 4.12](https://arxiv.org/pdf/1912.06854#page=26) give the differential criterion and restatement. The cases listed immediately after the conjecture include $(3,n,n),(4,n,n)$ and cubes, with the exceptional case separated; §4.5 reports numerical work through $c=20$. This citation alone does **not** prove all rectangles with $a\le4$. [Left to Solve](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical) displays the original target as open, with R1, R2 and R3 as alternative reductions. We prove an explicit test inside [R3.H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3) and the different [R1.H2.R2.H2.R1.H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3), without assuming the stronger standalone border condition of R2.H3.

## Theorem

Let $4\le a\le b$, $1\le c<r$, and put
\[
 D=ab-r=S+d=Ld+e,\quad 2\le d\le b-2,\quad 0<e<d,\qquad
 u=\min(a-3,b-d-1),\quad H=d+u .
\]
Suppose $u\ge e$ and $rd\le kD$, where $k=r-c$. Set
\[
 f=r-kL,\qquad w=k-f,\qquad h=d-e.
\]
If $f\le0$, the tangent map at $r$ general triples is onto. For $f>0$ the same conclusion holds if there exist integers $1\le T\le f$, $1\le v\le w$ with
\[
 T(L+1)+vL\le b,\quad C=H+1-TL>0,
\]
\[
 \boxed{\displaystyle
 \min_{0\le z\le T,\ z\in\mathbb Z}
 \left\{zC+v\max(0,(T-z)L-e+1)\right\}>T(h-1).}\tag{1}
\]
In particular $vL\le C$ and $v(TL-e+1)>T(h-1)$ suffice under the other hypotheses. At $r=\lceil abc/(S+c)\rceil$ this proves the predicted generic rank.

The point of (1) is that $L$ need not be as large as $e$. One source can be invisible to some nonzero receiver covector even for a general configuration. A rank defect forces **many** source relations to be invisible to the **same** receiver covectors. The cost of exceptional joint spans must be counted; directness for every tuple is not presumed.

## Realization and Gale formulation

Let $A,B$ have dimensions $a,b$ over $\mathbb C$. For $r$ general rank-one pairs $(x_i,y_i)$, let $V$ be the bilinear forms vanishing on the pairs, and
\[
 K_i=\{M\in V:M(x_i,-)=M(-,y_i)=0\}.
\]
Their dimensions are $D,d$ respectively: the selected row and column give $a+b-1$ independent conditions, and the other $r-1$ generic pure evaluations are independent on the remaining matrix block.

We use the [multiple-cut lemma, §§2–3](../../../../Research/2026-12-04/multiple-cut-gale/PROOF.md) (blob ce60231807e53e197fd3cd7c1a4c71a4fe1a6fe1). Here is the realization for clarity. For any at most $b$ distinguished labels we can work in common coordinates with independently general $d$-planes $K_i\subset T_i\subset V$, where the $T_i$ have dimension $H$ and every subset of $j$ enlarged planes has sum dimension $\min(jH,D)$. A nonempty open condition on those cuts then holds for general actual pairs.

Indeed use $b$ distinguished pairs $(w_i e_0+t_i e_1+e_2,y_i)$ with $y_i$ a basis, the $t_i$ distinct. Let $\beta(y_i)=1$, $\beta(g)=1$, $F\subset B^*$ of dimension $H+1$ containing $\beta$. For each extra row $\ell=3,\ldots,a-1$ take $L_\ell:B\to\ker\beta$ with simple spectrum on that kernel and eigenvalues different from $1$. Use pairs $(e_\ell+\theta e_0,z)$ for its $b-1$ eigenvectors there ($L_\ell z=\theta z$), and for the first $u$ rows add $(e_0+e_\ell,(I-L_\ell)^{-1}g)$. Complete with $(e_0,z)$ for a basis of $F^\perp$. This gives exactly $r$ pairs. The rows of a form in $V$ are $R\in F$, $Q\in B^*$, row two with values $-w_i R_i-t_iQ_i$, then $-RL_\ell+c_\ell\beta$, where the first $u$ scalars $c_\ell$ equal $-R(g)$ and the others are free.

At label $i$, $R_i=Q_i=0$ and $Q_j=(w_j-w_i)R_j/(t_i-t_j)$ for $j\ne i$. Free scalars satisfy $c_\ell=R(L_\ell y_i)$. These graph conditions define $T_i$; the first $u$ rows cut it by $R(g+L_\ell y_i)=0$. Graphs and cuts are independently variable: adjust any representing vector by a multiple of $y_i$ to have prescribed $\beta$-value without changing evaluation on $R_i=0$. The spectral requirements are simultaneous nonempty open conditions.

For the enlarged-plane sum before the free graphs, specialize $F$ to indicators of $H+1$ groups of sizes $m_j$ and make $w_i$ constant within, distinct between groups. For $z$ chosen labels, with $z_j$ in group $j$, the separate group ranks are $\min(z-z_j,m_j+1)$ by the Cauchy determinant (for the extra constant row send one source node to infinity). For $z\ge3$ balance the $z_j$, start with $m_j=\max(1,z_j)$, and add remaining coordinates first wherever the rank increases. This yields $\min(zH,b+H+1)$ since $2\lceil z/(H+1)\rceil+1\le z$. For $z=2$ use two different groups, and $z=1$ is immediate. The $a-3-u$ free independent graph rows add as many dimensions as possible on the kernel. Nonzero minors over the irreducible parameter space intersect, so these possibly different witnesses give all required subset ranks at once. On the indicated constant-dimension charts any nonempty open condition so obtained passes to actual pairs, then to unrestricted general pairs. This does not require all unselected normals to have minimal dimension at one special witness.

By linear Hall–Rado selection, $L$ of the cut planes have direct sum and $L+1$ span $V$: select $d$ independent representatives per label in the former case, and $d$ on $L$ labels and $e$ on the last in the latter. Each subset meets the required quota by the enlarged-plane sum formula. These are open conditions.

Choose a full-row-rank matrix $G$ of size $k\times r$ and vectors $z_i$ in $\mathbb C^c$ whose column matrix has kernel the row space of $G$ (transposed). A conormal to the original tangent image is a linear map $Z:\mathbb C^c\to V$ with $Z(z_i)\in K_i$. Such maps correspond bijectively to the kernel of
\[
 \Phi_G:\ \bigoplus_i K_i\longrightarrow V^k,\quad
 (M_i)\longmapsto\left(\sum_i G_{\ell i}M_i\right)_\ell .
\]
Indeed the pure third arms impose the common scalar evaluations defining $V$, and the relations on the $z_i$ are precisely the rows of $G$. It suffices to find one injective $\Phi_G$; if necessary perturb $G$ to full row rank. If $f\le0$, assign disjoint groups of at most $L$ labels to separate rows and use directness.

## Triangular reduction

Assume $f>0$. The budget gives $we\ge fh>0$, and $r=f(L+1)+wL$. Use $f$ source rows with $L+1$ labels each and $w$ receiver rows with $L$ labels each; all groups are disjoint. Each row has unit coefficients on its own group. In addition each receiver row may use each source label with a separately free scalar. For each source $s$ let $U_s$ be the kernel of summation on its planes. It has dimension $h$, and every nonzero relation has all components nonzero since any $L$ planes are direct. For receiver $j$ let $P_j$ be the direct sum in $V$ of its planes; $\dim V/P_j=e$.

Eliminating the source equations and the direct receiver variables gives a map
\[
 B_\alpha:\bigoplus_s U_s\to\bigoplus_j V/P_j,\qquad
 (M_s)\longmapsto \left[\sum_{s,i}\alpha_{jsi}M_{si}\right]_j .
\]
If it is generically deficient, both kernels (right and left) are nonzero by the budget. Generically every source projection of the right kernel and every receiver projection of the left kernel is nonzero: their dimensions are generically constant and equal within each type by permutations of the actual labels, groups and scalar parameters. Thus choose a right vector with **every** $M_s\ne0$ and a left vector with **every** $\lambda_j\in P_j^\perp$ nonzero, avoiding finitely many proper subspaces. At maximum rank differentiation in each free scalar gives
\[
 \lambda_j(M_{si})=0\qquad\text{for every }j,s,i. \tag{2}
\]
For example extend the right vector to a rational kernel section on a maximal-minor chart, differentiate and apply the left vector. We will exclude (2) using just $T$ sources and $v$ receivers.

## Conditional dimension cost

Their total label count is at most $b$, so use the genuine cut family above, with enlarged planes fixed. All dimension counts below are relative to the product of Grassmannians of choices of the cuts. We work on the open of the stated source and receiver dimensions.

Process the selected sources sequentially, choosing a projective nonzero relation in each. Given the previous choices let $P$ be the span of all their components, of dimension $p\le(T-1)L$. A source is bad if its components increase $p$ by less than $L$. Each ordinary step adds at most $h-1$ to relative dimension. We claim that a bad step adds at most $h-1-C$.

For one new source before cuts, write
\[
 R_0=\ker\!\left(\bigoplus_{i=1}^{L+1}T_i\overset{\sum}{\longrightarrow}V\right),
 \qquad \dim R_0=(L+1)H-D.
\]
For any nonconstant coefficient vector $\gamma$, the map $R_0\to V$, $M\mapsto\sum_i\gamma_iM_i$, has rank at least $H$. Indeed for the map with both the ordinary and weighted sums, subtract a multiple of the first output from the second to obtain a zero class of size $j\in[1,L]$. Projection to the second output has rank $\min(D,(L+1-j)H)$ and its kernel supplies at least $\min(D,jH)$ dimensions in the first. Their sum is at least $D+H$ because $LH\ge D$ (from $u\ge e$). Subtract the rank $D$ of ordinary summation.

For a bad relation some nonconstant $\gamma$ gives a weighted sum in $P$. Its class modulo the constants and scaling has dimension $L-1$. For fixed class the above rank costs at least $H-p$ linear conditions. Restrict to relations with every component nonzero. Requiring a fixed such component to lie in its independently chosen $d$-plane in $T_i$ costs $u$ dimensions for each $i$. Thus the bad-step relative dimension is at most
\[
 \dim R_0-1-(H-p)+(L-1)-(L+1)u
 =h-1-(H-p-L+1)\le h-1-C.
\]
This is a fiber bound **for each fixed preceding tuple**; it does not assume that all possible source tuples always give direct sums.

After $z$ bad steps the relative dimension is at most $T(h-1)-zC$, and the final component span has dimension $p\ge (T-z)L$. For each receiver, a nonzero $\lambda\in P_j^\perp$ cannot generically vanish identically on any of its enlarged planes $T_i$: the other $L-1$ cuts together with $T_i$ span $V$. To see this, in $V/T_i$ choose $D-H\le(L-1)d$ representatives with at most $d$ from each remaining plane. The projected enlarged sums have ranks $\min(D-H,jH)$, as needed for Hall–Rado. Hence, for fixed final component span, the projective covector annihilating it has dimension at most $D-p-1$, and vanishing on each receiver cut costs $d$ further conditions on that cut. Projecting out the covector, the relative dimension contribution is at most
$\min(0,D-p-1-Ld)=-[p-e+1]_+$, where $[x]_+=\max(x,0)$.

Summing over the $v$ independent receiver groups and the finitely many bad-step patterns, (1) makes the relative dimension negative. The offending incidence is closed on constant-rank charts after projection because the auxiliary vectors are projective. Its complement therefore transfers to general actual pairs. This contradicts (2), proving injectivity. Surjectivity of the tangent map implies dominance over $\mathbb C$; a smaller number of summands than the ceiling cannot dominate by the parameter count. A nonzero maximal minor has total degree at most $2abc$, so successive univariate interpolation gives a witness with each original factor entry in $\{0,\ldots,2abc\}$, as required by the rectangular bounded-factor target.

## An unbounded perfect test case

For odd integers $t\ge3$, put $x=t^2$ and
\[
 a=210x,\quad b=805x,\quad D=1225x,\quad m=138x-1,\quad
 r=mD,\qquad c=m(1015x-2).
\]
Then $ab=(m+1)D$, $S=1015x-2$, $r(S+c)=abc$, $b<c<r<(a-1)(b-1)$. Consequently $c$ is also the R3 endpoint $\lfloor rS/(ab-r)\rfloor$. No R3 pencil applies: $b,c$ are odd, and for the even axis $a$, $2(bc-r)> b(b+c-2)$ since $c>b+2$ and $r<2c$.

Here $d=210x+2$, $L=5$, $e=175x-10$, $h=35x+12$, $u=210x-3$, $k=md$, $f=me$, $w=mh$. Choose $T=56x$ and $v=21x$. The label budget is $441x\le b$, $C=140x\ge vL$, and
\[
 v(TL-e+1)-T(h-1)=245x^2-385x>0.
\]
Thus the predicted rank holds throughout this family. Also $\gcd(D,d)=1$: any common prime cannot divide $x$ (which is odd) and neither 5 nor 7 divides $d$. The primitive batch size $D/\gcd(D,d)$ exceeds $b$. Here $e>L$, so for a single source and **any** fixed nonzero relation, some nonzero receiver covector necessarily annihilates its at most $L$ independent components. This explains why a many-source condition is useful even when the one-source simultaneous nonannihilation criterion cannot hold. This comparison is not an assertion that all other proofs miss the example.

## Limits

The result does not cover $d\ge b-1$, arbitrary small $u$, or arbitrary failed incidence budgets. A failed sufficient test is not a defect. This proves neither the full rectangular step nor the original conjecture. It uses the same genuine cut family as [the one-source method](../../../../Research/2026-12-07/bilinear-nonannihilation-gale/PROOF.md), but charges exceptional weighted relations in several different sources before imposing the common receiver conditions.

