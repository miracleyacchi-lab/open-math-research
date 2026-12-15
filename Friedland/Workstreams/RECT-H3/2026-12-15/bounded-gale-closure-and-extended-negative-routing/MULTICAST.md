# Several exceptional labels on the same owner cluster

Paper theorem. At repository snapshot 6645372559c90d31b4cfd6e24f58f6e24202422c use the definitions of DEEP_CLUSTER, the packet and normalized unit of NEGATIVE_BEYOND, and their stated dependencies. Write $s$ for the lower size, $t=s+1$, $W=s(s-1)$, $Y=E-sL=L-J$, $\kappa=Y+W$. In the strict negative interval $sL<E<f(t)$, $t\le a$, we have $J>t(t-1)$ and $a\ge2s+1$.

**Theorem.** Assume $s\ge60$. Either of the following suffices for H3:
\[
 20\le Y<W,\qquad\text{or}\qquad
 Y\ge W,\quad Y^2+2WY\le(\lfloor s/2\rfloor-1)LW .
\]
In particular **every** $Y\ge20$ is allowed if $L\le(\lfloor s/2\rfloor-3)W$, since $Y<L$. There are no residue, parity or divisibility gates here. Neither $Y<20$ in full generality nor the unrestricted large-$Y$ region is claimed.

## 1. Clusters, actual labels, integer budgets

As in DEEP_CLUSTER put $s$ actual owners' labels on each of the $c$ coordinate slices. Of the $r-sc=(cY+\sigma)/L$ other labels use $v=\lceil cY/L\rceil$ as exceptions; all labels always supply the radial arms. Within a cluster of $k$ owners and $m$ exceptional labels take the exceptional third vectors to be
\[
 z_j=\sum_{i=1}^k\lambda_{ji}e_i,\qquad 1\le j\le m,
\]
where the matrix has no zero entries or zero two-by-two minors (distinct positive Vandermonde nodes suffice). The owner dual matrices $F_i$ must kill their own two marked spans, every radial, and the ordinary tests allocated below. At each exception $j$, both arms of $\sum_i\lambda_{ji}F_i$ must vanish. These are genuine tangent columns. Each owner provides $W$ directed ordinary crosses through the same perturbations as NEGATIVE_BEYOND, including shared edges when needed.

When $20\le Y<W$, we may suppose $L>2W+2Y$: otherwise $q=1$ since $J>W>Y$, and $J-R=L-2Y\le2W$ is already covered by NEGATIVE_BEYOND. Take all $m=1$ in this case. When $Y\ge W$, put $M=\lfloor s/2\rfloor$ and split $v$ into $\lceil v/M\rceil$ groups of size $M-1$ or $M$. Indeed $v>Y/2\ge W/2>M(M-1)$, so the deficit from the rounded-up multiple of $M$ can be spread one per group. In either case the cluster count is greater than ten.

For a cluster let $h=\lfloor mL/Y\rfloor$, $A=mL-hY$. If the sum of these $h$ is at least $c$, take any positive sizes $k\le h$ summing to $c$ (cluster count $\le v\le c$). Set every owner's ordinary demand $P_i=W$, giving $\sum_{\rm cluster}(\kappa-P_i)=kY\le mL$.

Otherwise take sizes $h,h+1$ summing to $c$, possible since $vL/Y\ge c$. The cluster total demand is $k\kappa-mL$.
* At size $h+1$ give one owner $W+Y-A$ and all others $W$.
* At size $h$ the total is $hW-A$. For $Y\ge W$, $h\ge Y/W+1$ by the theorem's gate. This total is at least $W$; give $W$ to as many owners as possible, the remaining amount to one of these in addition, and zero to the others.
* For $Y<W$ at size $h$, give one owner zero and the other $h-1$ owners $W$ plus increments summing to $W-A$. Each increment can be chosen at most $Y$ with at most one odd: use even slots of size $2\lfloor Y/2\rfloor$ greedily with a final remainder, since $(h-1)(Y-1)>2W(Y-1)/Y>W$ by $L>2W+2Y$.

Thus always $P_i=0$ or $W\le P_i\le\kappa$, at most one odd per cluster, $\sum P_i\le cW$, and $d_i=\kappa-P_i\ge0$ satisfy $\sum_{\rm cluster}d_i\le mL$. Each cluster has a positive demand, and its sum is at most $kW+Y$.

## 2. Ordinary templates and clean shared units

Round one unmatched odd demand up if necessary (there is room by parity, and discard one excess directed column in the rank calculation). Subtract one from each remaining odd demand, using one shared undirected edge for each pair, with endpoints to be matched. All positive ordinary lists now have even lengths at least $W$. Let $B$ be the number of shared edges. Concatenate ordinary lists in cluster order and tile with $B$ short templates of length $W-2$, all others of length $W$, padding to $c$ with unused templates. A short template also has one shared unit reserved. Put one short template at the first start in each of the first $B$ clusters; every cluster has a start since a preceding tile covers strictly less than $W$ inside it. Total length suffices, so all placements exist. Every template meets at most two ordinary owner lists, every cluster at most two short templates. If $B=1,2$, take four clusters without endpoints first. For $B\ge3$ match the $2B$ endpoints to two copies of each short template, avoiding clusters fed by its ordinary pieces: any selection of at most $B-1$ templates collectively allows at least $2B-2$ endpoints, and all templates together allow all endpoints. The same placement is immediate for $B=1,2$ by the order chosen. For full templates use ordinary ordered stars; for short ones use section 2 of NEGATIVE_BEYOND, including its two-disjoint-pairs construction. The specialized ordinary terms really are divided differences of genuine arms.

Let $K=L/20+1$ for $Y<W$, $K=L/[2(s-1)]+1$ otherwise. Then $k\le K$. One owner receives ordinary tests from at most $4+Y/W$ templates; one cluster from at most $k+Y/W+4$, since at most two intersecting templates are short and their combined discount is at most four. Match templates bijectively to actual owner groups, forbidding a source in any ordinary recipient cluster or its paired cluster, and in either cluster of a shared edge on that template. At most $6K$ sources are forbidden per template and at most $2(K+Y/W+4)+1$ templates per source, even accounting for the shared edge. Their sum is below $L/2<c$: for $Y<W$ use $8K+11\le0.4L+19$, otherwise $8K+2L/W+9\le4L/(s-1)+2L/W+17$. Thus Hall applies. In particular all ordinary sources are outside the entire target cluster and a given source supplies ordinary tests to at most two owners. This last fact is important for the joint exceptional rank.

## 3. Fixed-label spaces and estimates

For a coupled pair of clusters use the normalized unit of NEGATIVE_BEYOND: take anchors $\alpha,\beta$ in the two endpoint owners, and on the shared edge $j,k'$ specialize $x_j=x_\alpha+\tau u', y_j=y_\beta+\tau v'$. Divide only the endpoint radial equations at $j$ by $\tau$. At zero the shared tests separate into one test per endpoint; on each other matrix keep the radial $(\alpha,\beta)$. These are unchanged from DEEP_CLUSTER except for using one leaf. Neither anchor nor shared source occurs in the ordinary graphs of either cluster.

Work on one cluster at this specialization or generically for an unpaired cluster. Fix its own marks, its $m$ exceptions, all source groups of its ordinary tests, and in the paired case the two shared labels and partner anchor. Leave $N$ exterior labels:
\[
 r-N\le (2K+Y/W+4)s+m+3 .
\]
For each owner $i$ let $v_i$ count the labels in its own incoming ordinary groups, so $v_i\le(4+Y/W)s$. Before exterior radial tests, its matrix space has dimension $N+d_i$. Indeed projecting out its $s$ marks leaves each incoming group independent on the first axis, and jointly independent on the second, including the special rectangle of size at most three. On nonendpoints the two anchors' genuine diagonals and the off-diagonal fit in that rectangle along with the leaf radial. The endpoint normalized cells are as in NEGATIVE_BEYOND. All other fixed radials are independent generic scalar tests up to capacity. Here
\[
  s+m+v_i+5\le 5.5s+L/(s-1)+5 < b/4
\]
by $s\ge60$, $L>s(s+1)$, $b\ge L/2$. The number of fixed marks and exterior tests is consistent with
\[
 N>mL+2aK+b,\qquad N\ge4a-6,\qquad f(2s)-E>mL+K+2 . \tag{1}
\]
To check these, $ab/L\ge 1/(1/a+1/b)>1.86s$ using $a\ge2s+1$, $b\ge L/2$. When $Y\ge W$, $r-N\le1.25L$, $2aK/(ab)\le2/(s-1)+2/b<0.036$. Consequently $N-2aK>(1/3-0.036)ab-1.25L>(s/2+1)L$, since $r>ab/3$. When $Y<W$, $r-N\le(2/20+7/L)sL+4$ and $2aK\le0.2ab+2a$, so $N-2aK>2L$ by the same lower bound on $ab/L$. These imply the first two estimates (also $K>2$). Finally $f(2s)-E=sL-4s^2+2s-Y>(s-6)L$.

## 4. Joint exceptional restriction before exterior labels

Write the exception labels as $(X_j,Y_j)$ and their spans as $X_*,Y_*$. The output for an individual exception is the pair of functionals on the first and second axes annihilating $X_j,Y_j$, respectively, of total dimension $L$.

When $m=1$, the exceptional restriction on each owner has image the full output subject only to annihilating that owner's two marked spans. Indeed killing the exception as well drops the previous dimension by $L-2s$ exactly: the same rectangle proof works after that extra projection since $a-s-1\ge s$ and the second-axis bound still holds. Any two owners' images span the full output by independence of their $2s$ marks modulo the exception. This is precisely the single-exception calculation of DEEP_CLUSTER.

Suppose now $m\ge M-1$ in the $Y\ge W$ regime. Write $U_i,V_i$ for the two owner spans and $B_i$ for the span of second vectors in its active ordinary groups. The joint image of one owner contains all lists
\[
 (p_j,q_j)=(F_i(-,Y_j), F_i(X_j,-))
\]
satisfying
\[
 p_j(U_i)=0,\quad q_j(V_i+B_i)=0,\quad
 p_j(X_j)=q_j(Y_j)=0,\quad p_j(X_\ell)=q_\ell(Y_j).
 \tag{2}
\]
This assertion is only a lower bound; in particular it does **not** assume the ordinary rectangles stay independent after projecting out all exceptions.

To prove it, prescribe the columns at all $Y_j$ and rows at all $X_j$ compatibly by (2), killing $U_i,V_i$ in the usual sense. Set columns on $B_i$ to zero, which satisfies every active ordinary and corresponding radial test. At the special columns, if present, impose the normalized or ordinary special cells. The at most three first vectors needed there are independent modulo $U_i+X_*$, whose codimension is at least $s/2$, and the special columns are independent modulo $V_i+B_i+Y_*$. Thus their values can be chosen as required, with the prescribed exceptional rows. After these choices the homogeneous freedom has dimension at least
\[
 (a-s-m)(b-s-m-v_i-5)>(s/2)(3b/4)>r-N,
\]
using $r-N\le1.25L$. All remaining fixed scalar tests concern generic independent pairs outside the named sets, hence can be given any right sides by the generic decomposable scalar test after quotient. This proves (2). In particular the dimension of this subspace is $m(L-2s-v_i-m+1)$: the $m(m-1)$ off-diagonal compatibilities are independent. It exceeds $2L$, since $s+m+v_i+5<b/4$, $s<L/60$ and $m\ge29$.

For support on at least three owners, the **sum** of their exception maps, each scaled in position $j$ by $\lambda_{ji}$, is onto the whole $mL$-space. Indeed a common annihilator is represented at each position by vectors $u_j$ modulo $X_j$ and $v_j'$ modulo $Y_j$. By (2), for each supporting $i$,
\[
 u_j\in U_i+X_*,\qquad v_j'\in V_i+B_i+Y_* .
\]
This follows by testing just one $p_j$ or $q_j$ that vanishes also on the entire opposite exceptional span. The intersection of any three generic $U_i$ modulo $X_*$ is zero because $3s\le2(a-m)$. The intersection of the three second spaces modulo $Y_*$ is also zero: the union of their displayed vectors and all exceptions has fewer than $b$ distinct labels by the $b/4$ bound, and no label belongs to all three second lists. Indeed the owner groups are disjoint, the active groups are outside the cluster, and no active group serves three owners. Thus $u_j$ and $v_j'$ are represented by linear combinations of the exceptions alone. Write their off-diagonal coefficients as $u_{j\ell},v'_{j\ell}$. Testing the free shared value $p_j(X_\ell)=q_\ell(Y_j)$ for $j\ne\ell$ gives
\[
 \lambda_{ji}u_{j\ell}+\lambda_{\ell i}v'_{\ell j}=0
\]
for each supporting owner. Two owners and the nonzero two-by-two minors force both coefficients zero. This proves surjectivity.

## 5. Exterior incidence and conclusion

A singleton nonzero support would kill its owner marks and at least one exception separately; this is impossible by $f(t)-E\ge1$, even omitting the one specialized radial. For support $I$ of size at least two, if exterior evaluations are independent, each exterior second factor costs $|I|$. The exceptional map has rank at least $\sum_{i\in I}d_i$: for $m=1$ this follows from its rank $L$; for $m>1$ and two owners use the individual bound $>2L$ and $\kappa=Y+W<L$; for three or more use the full $mL$ just proved. Thus after common projectivization the relative dimension is at most $-1$.

For dependent evaluations the argument of DEEP_CLUSTER §4 is unchanged apart from $\sum d_i\le mL$ in place of $L$. Explicitly, at a general point of a putative positive kernel bundle take a minimal dependent set of $j\ge2$ evaluations, uniform by exterior permutation symmetry. Discard all exceptional sum constraints. A constant-ratio relation expresses one matrix using the others at cost $j-1$, and prescribes one basis matrix on two owner groups. Its freedom is at most $[N+E-f(2s)+1]_+\le N-mL-K-1$ by (1), ignoring the one specialized radial. The other $j-2$ matrices each cost $N+d_i$; exterior second factors cost $(j-1)N$. A varying ratio instead uses the two weighted spaces of first forms of dimension $a-s$ on $2(a-s)-1$ selected positions as in DEEP_CLUSTER. Their intersection on that restriction is one by the rank-four quadratic argument, available since $N\ge4a-6$. The relative projective dimension is bounded above by
\[
 -N+mL+(j-1)(2(a-s)-1)+b-2s-1<0
\]
by (1). All nonzero matrices have rank at least two since the unaffected generic pairs already exclude rank one. These estimates exclude every dependent case as well.

The normalized paired systems thus have trivial kernel at zero, and the nonzero minors persist. The finitely many cluster or paired-cluster opens intersect on the same irreducible pair space. Divided columns, persistence at nonzero parameters, lifting by the radial arms, and the ordinary grid argument give H3 as claimed. None of the finite arithmetic or matrix tests is used as an infinite-case inference.
