# A radial-only period extension for perfect negative formats

This is a characteristic-zero paper theorem with an explicit degeneration, not a formal verification. It closes the previously displayed perfect residual family $L=211n,Y=130n$ and many other fixed ratios for arbitrarily large $n$. It does not claim arbitrary rectangular H3.

**Theorem.** Let $s\ge100$, choose integers
\[
 2s<k\le4s,\qquad 3k/5<p<2k/3,\qquad a=sk+p .
\]
Let $n_0$ be the smallest even integer at least
\[
 \max\!\left(s+2,\left\lfloor\frac{s(s+1)}{k-p}\right\rfloor+1\right).
\]
Then for every integer $n\ge n_0$ set
\[
 b=kn+2-a,\quad L=kn,\quad c=k(b-n),\quad r=a(b-n).
\]
The generic rank of $a\times b\times c$ is the expected $r$. This includes the named strict H3 cases whenever additionally $a\le b$. The first two axes may be interchanged for the other cases. In particular the preceding open residual family $(s,k,p)=(100,211,130)$ is covered for all $n\ge126$, including all its previously displayed large strict parameters.

## 1. Arithmetic and the local primitive component

Throughout $c>b$ and $c<(a-1)(b-1)$; indeed $b\ge2k-p+2$, $b-n=(k-1)n+2-a>0$, and the inequalities follow at $n=s+2$ and then by increasing $n$ (for the upper inequality use $c\le k(b-1)<(a-1)(b-1)$). Also $\min(a,b)\ge2s+1$. Since $L+c=kb$, the critical rank is exactly $abc/(L+c)=r$. The deficit is $E=an=sL+Y$, with $Y=pn$, $J=(k-p)n>s(s+1)$, as required for the strict negative interval.

Split the $c$ third coordinates into $b-n$ components of $k$ owners each. Within one component there are exactly $sk$ internal owner labels and $p$ internal exceptions, so $r_0=sk+p=a$ internal pairs; all other $r-r_0$ labels only contribute their genuine radial arms to this component. Third factors and routed ordinary columns are supported entirely inside their own component (no need for cluster confinement inside a component). The results below exhibit a full-rank specialization for one component with arbitrary other labels treated radially. Its rank condition is open on the common actual pair space. Relabeling shows the open for each other component is likewise nonempty, hence all finitely many opens intersect; it is not necessary for their different chosen specializations to coexist. The quotient of the genuine radial arms then fills all components separately, and a nonzero full minor persists for the true divided-column perturbation, as in FRESH-AXIS and the multicast theorem.

## 2. Base witness at $n=n_0$

Partition the $p$ exceptions inside one component into groups of size two and, if odd, one group of size one. Every double group has lower owner size $\lfloor2k/p\rfloor=3$; the singleton has upper owner size two. Give the singleton its upper size first if present, and give the doubles size three or four to sum to exactly $k$. This is possible because the lower count is strictly below $k$ and the upper count equals $2p>k$ (if the singleton is present, assigning it size two still leaves lower count $3(p-1)/2+2<k$ or equal to $k$). Let $W=s(s-1)$ and $A_2=(2k-3p)n_0$. The elementary bounds
\[
 n_0\le\max(s+3,s(s+1)/(k-p)+2),\qquad A_2<W,\qquad W<Y<3W
\]
follow using $(2k-3p)/(k-p)<1/2$, $2k-3p<k/5$, $k\le4s$, and $s\ge100$; they hold for both terms of the displayed maximum. In each cluster with $u$ owners and $m$ exceptions, allocate ordinary demand $u(Y+W)-mL$:
- a lower double has $3W-A_2$, allocated to two owners in amounts $W$ and $2W-A_2$, one owner zero;
- an upper double has $4W+Y-A_2$, allocated as $W$ to three owners and $W+Y-A_2$ to the last;
- an upper singleton has $2W+2Y-L$, allocated as $W$ to one owner and $W+(2p-k)n_0$ to the other.

All positive demands are at least $W$ and even by choice of $n_0$. They sum to exactly $kW$. Order the lists by cluster and tile with $k$ packets of length $W$. Each tile meets at most two owners and at most two clusters. Each cluster demand is below $7W$, so it touches at most eight tiles. Match each tile to one of the $k$ actual owner donors avoiding its recipient clusters. A tile forbids at most eight donors, and each donor is forbidden by at most eight tiles, so Hall holds. The whole size-$s$ cross packet can split arbitrarily in two even pieces by the ordered star subset-sum construction of the preceding manuscripts. All transfers are genuine first-order divided differences supported on their prescribed target. Give the exception in each cluster coefficients with every two-by-two minor nonzero.

The required local rank is exactly the unpaired scalar and exterior argument of the multicast + free-count manuscripts, with $m=1,2$, cluster size at most four, $Y\ge W$, and no shared-unit specialization; the placement above replaces only their global allocation. To specify the quantitative gates, sort the first two axes for the local estimates: $b_{\max}\ge L/2$, $a_{\min}\ge2s+1$, $r>ab/3$. The cluster contact bound above is stronger than $u+Y/W+4$, and each positive owner list is at most $W+Y$, so it touches at most $3+Y/W$ templates and its active ordinary labels satisfy $2v_i\le P_i$ as in FREE-COUNT ($P_i\ge W$, $8s\le W$). With $K=L/[2(s-1)]+1$ bounding four, the stated fixed labels bound, second-axis bound, and $N>mL+2a_{\min}K+b_{\max}$, $N\ge4a_{\min}-6$, $f(2s)-E>mL+K+2$ follow from the multicast $Y\ge W$, $s\ge60$ estimates. Those estimates were local and did not use how many ordinary source groups exist outside the cluster except as available actual labels; here we have provided the entire support explicitly. The one-owner two-exception lower bound in FREE-COUNT holds since $2v_i\le P_i$. Thus the base full component rank follows.

In this base witness all $r_0=a$ internal first vectors may be assumed to form a basis (a generic open condition, independent of the already established open rank). For use at larger $n$, augment each exception's support by its neighbors in the interval partition of $k$ owner intervals of length $p$ and $p$ exception intervals of length $k$. A base support has size at most four and the new interval support at most three, so each augmented support has size at most seven. Adding nonzero coefficients on the extra edges preserves the full base rank by openness, starting at the old zero coefficients. From now on fix these augmented supports and those coefficients. The ordinary routing from the base is unchanged. We no longer impose any small-cluster confinement within this primitive component.

## 3. Radial-only extension by one $n$-step

Increase $n$ by one, so $b$ increases by $k$ and $r$ increases by $a(k-1)=k(a-s)-p$. Inside the component keep all existing first vectors and use the direct sum of the old second-factor space and the new $k$ coordinate directions. Embed all old internal and old exterior second vectors into the old part. The new labels are purely exterior to this component and use only their radial arms. In the fresh-axis first-factor quotient the owner row subspaces $U_i$ and exception rows $t_j$ are unchanged; the problem on the added second-coordinate directions involves only the new radials in that fixed quotient. No ordinary or first-free columns from old internal labels are needed there.

Find $k$ matchings of exceptions into distinct owners using only the interval-overlap edges, so that every matching covers every exception and each owner is matched $p$ times overall. This follows by taking the bipartite multigraph with edge multiplicity the integer overlap length in the interval partition. Every exception vertex has degree $k$, each owner degree $p<k$. Color the edges with $k$ colors: e.g. add dummy vertices and edges to make a $k$-regular bipartite multigraph with equal sides, remove a perfect matching by Hall, and iterate. Every real exception is matched in every color and every owner in exactly $p$ colors. Use one matching for each of the new $k$ basis second vectors $e_\beta$.

For each $\beta$ construct an $(s+1)$-plane $P_\beta\subset A^*$. In an abstract $(s+1)$-space choose generic distinct vectors $u_i$, one per owner, with any up to seven independent. Write $P_\beta$ as the image of a linear map from this abstract space, prescribing coordinates by evaluation against the fixed internal first basis of $A$. On the $s$ coordinates of owner $i$ choose a basis of $u_i^\perp$ (the $s$ linear forms killing $u_i$). On exception coordinate $e_j$ choose a linear form $w_j$ killing all $u_i$ in that augmented support **except** its matching owner, where it is nonzero. This is possible since that support has size at most seven and $s\ge100$. The map is injective already using the owner coordinates: a vector in its kernel is simultaneously on all lines $\mathbb C u_i$. In particular $P_\beta\cap U_i^\perp$ is the one line generated by the image $\ell_{i,\beta}$ of $u_i$.

Now use $a-s-1=g-1$ new exterior labels per basis direction $e_\beta$, with their first vectors any basis of $P_\beta^\perp\subset A$. For owner $i$ their projected radial span in $G_i=A/U_i$ has dimension $g-1$, by $\dim(P_\beta\cap U_i^\perp)=1$. Thus modulo these radials each owner leaves one first coordinate in the $\beta$ summand, dual to $\ell_{i,\beta}$. The genuine exception row $t_j$ projects to a nonzero vector confined to its matching owner, exactly by the chosen $w_j$ and the nonzero supported coefficient. These matchings are disjoint within $\beta$, so the remaining quotient is exactly one coordinate for each *unmatched* owner. Each owner is unmatched at precisely $k-p$ values of $\beta$.

There remain $k-p$ new labels, as
\[
 k(a-s)-p-k(g-1)=k-p .
\]
Give all of them the same first vector $x_*$ chosen outside the finitely many hyperplanes $\ell_{i,\beta}(x_*)=0$. One exact choice is available by taking all $u_i=(1,t_i,\ldots,t_i^s)$ at distinct scalars $t_i$, the owner coordinate forms $T^h-t_i^h$ ($1\le h\le s$), and the exception coordinate form $\prod_{i\in N_j\setminus\{\operatorname{pin}(j)\}}(T-t_i)$. Then $x_*$ is the difference of the two first internal basis vectors corresponding to $T-t_1$ and $T-t_2$ respectively, evaluating everywhere as $t_2-t_1\ne0$. Give their second vectors in the new $k$ axes as the rows of a Vandermonde-type $(k-p)\times k$ matrix with every $(k-p)$-minor nonzero. For owner $i$ the radial columns of these labels project to exactly that matrix on its $k-p$ unmatched axes with nonzero diagonal scaling by $\ell_{i,\beta}(x_*)$. They therefore fill that owner's entire new first-coordinate summand. Radials may be used separately for every owner, since the third-free derivative gives all third coordinates independently. This fills every remaining new coordinate and proves the induction without any generic-subspace inference about a carried path. Repetition yields all $n\ge n_0$.

Finally the first perturbation witnesses become an honest tangent span by adjoining the original radial and other actual columns, taking the nonzero regularized full minor and specializing at some nonzero parameter. The same bounded-grid argument as the prior multicast theorems supplies the official integral factors. At strict dimensions the expected lower bound gives equality of generic rank.

## Scope

The period-extension argument itself applies whenever there is a full primitive base witness with all internal first vectors independent, an augmented support of size at most $s+1$ per exception admitting these balanced pinning matchings, and the radial label count changes accordingly. The constructed base and count above verify all those requirements on the stated family. They do not furnish a base for arbitrary $a,s,k,p$ or treat nonperfect global budgets; those remain open.
