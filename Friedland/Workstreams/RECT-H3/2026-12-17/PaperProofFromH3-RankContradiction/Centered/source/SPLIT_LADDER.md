# Split ladders: distributing one donor packet among many receivers

**M.** This is a sufficient actual-tangent construction, not a claim of universal feasibility. Use the cyclic single-full-pivot quotient of FIRST_GAP §1 and the plain ladder of SECOND_GAP §1. Work over $\mathbb C$. Write $M_i$ for owner sizes summing to the critical rank $R$, $0<M_i<b$, and put
$$
 K_g=b-M_g,\quad d_i=M_i-K_{i+1}\ge0,\quad
 e_g=c-M_g-M_{g-1}>0,\quad N_g=R-M_g-M_{g-1},\quad X_g=K_ge_g-N_g.
$$
Use $Y_i=[y_{ij}]$, $P_g$ the middle quotient by $Y_g$, and $Q_g$ the third quotient by $[Z_g\ Z_{g-1}]$. A packet at $i$ may use any receivers other than $i,i+1$. Different packets at $i$ use disjoint labels. Labels may be left unused.

## 1. The two lists of tokens

Fix $d=d_i\ge1$. Take a packet with $k\ge d+1$ core labels and $0\le q\le d$ tails, so $p=k+q$ distinct labels at this donor. Assign each token independently to a permitted receiver, with repetitions allowed:
$$
  k+d+1-2\ell\quad(1\le\ell\le d),\qquad
  d+q+1-2h\quad(1\le h\le q).
$$
Call the assignments $\alpha_\ell,\beta_h$. The total number of derivatives is $dp$. Examples:

* $q=0$: one plain packet splits into $d$ tokens, with no change of size. Core sizes $d+1,d+2$ give respectively $2,4,\ldots,2d$ and $3,5,\ldots,2d+1$.
* $k=d+1,q=d$: one packet of size $2d+1$ gives exactly $1,2,\ldots,2d$.
* $k=d+2,q=d$: size $2d+2$ gives the two lists of odd numbers $3,\ldots,2d+1$ and $1,\ldots,2d-1$ with step two.

Each token encodes **specific** products, not arbitrary independent derivatives. Write product $(j,v)$ for $P_g y_{ij}\otimes Q_g z_{iv}$ at its assigned receiver $g$.

* At core evaluation $v$, take the $d$ smallest core indices $j\ne v$. Each gives product $(j,v)$ at $\alpha_{\min(j,v)}$. Thus token $\ell$ occurs once at each of the $k-\ell$ later core evaluations, and $d+1-\ell$ times at evaluation $\ell$.
* At tail evaluation $h$, each earlier tail $r<h$ gives a product with middle label $r$ at $\beta_r$. The other $d-h+1$ derivatives go to $\beta_h$. They have evaluation $h$ and middle columns equal to independent combinations on the $k$ core labels **before receiving projection**, as specified in §2. Token $h$ therefore contributes $d-h+1$ at $h$ and one at each of the $q-h$ later tails.

An evaluation at a given receiver has one ordinary product in addition to the derivatives assigned there. It does not receive extra copies of that ordinary product if multiple tokens go there.

## 2. Proof using one common family of genuine rows

Write $F_i=P_{i+1}Y_i$ and $W_i=\ker F_i$. On a common open every restriction of $W_i$ to $d$ coordinates is invertible, by the complementary maximal minors of $F_i$. For each evaluation $v$ the normalized kernel rows of FIRST_GAP (1) have joint components, for $w\in W_i$,
$$
 \sum_{j\ne v} w_j\frac{V_{jg}-V_{vg}}{u_j-u_v}
       P_g y_{ij}\otimes Q_g z_{iv}.
$$
Here these are the **within-packet** rows: as in SECOND_GAP use full slopes $\lambda_A+\eta u_j$ with separate packet centers, and partial velocity vectors $\eta\zeta V_j$ on plain packets. Send $\eta$ to zero first after the full-pivot normalization, so all other packets and waste disappear. Normalize the plain kernel rows by $1/\zeta$ before sending $\zeta$ to zero. If using charged packets separately, leave their velocities unscaled by $\zeta$; the overflow test of FIRST_GAP (4) then sees only those charged packets. Within-packet limits below are taken afterwards. Denote the partial velocity coordinate of receiver $g$ by the unit vector $E_g$.

Choose an integer $P>d$ and a second parameter $0<\rho<1$. For core labels $j=1,\ldots,k$ put
$$
 u_j=\tau^{Pq}\rho^{k-j},\qquad
 V_j=\tau^{q+1}\rho^j E_{\alpha_j},
$$
extending $\alpha_j$ arbitrarily to $j>d$. For tails $h=1,\ldots,q$ use
$$
 u_h=\tau^{P(q-h)},\qquad V_h=\tau^h E_{\beta_h}.
$$
Core and tail indices denote separate labels. Take $\tau\to0$ at fixed $\rho$, then $\rho\to0$. For sufficiently small nonzero parameters the slopes within each packet are distinct.

At a core evaluation the common internal exponent is $q+1-Pq$; a tail term has exponent $h-P(q-h)$, strictly larger since $P>q$. Remove the common factor. As $\rho\to0$, the core divided difference for $j\ne v$ has leading term
$$
             -\rho^{j+v-k} E_{\alpha_{\min(j,v)}} .
$$
Choose the $W_i$ basis dual to the $d$ selected coordinates. On division by the selected signed power all unselected indices other than $v$ have larger exponent and disappear. This proves the core list, including the all-pure case $q=0$.

At tail evaluation $h$ the leading vector factors for earlier tails $r$, core labels $j$, and later tails $s$ are respectively
$$
 -\tau^{r-P(q-h)}E_{\beta_r},\qquad
  \tau^{h-P(q-h)}E_{\beta_h},\qquad
 -\tau^{h-P(q-s)}E_{\beta_h}.
$$
The three ranges are strictly ordered. Take the first $h-1$ basis rows with unit restrictions to the earlier tails. Normalizing each by its leading factor gives the indicated pure derivatives. For the remaining rows use a basis of
$$
       U_h=\{w\in W_i:w_r=0\text{ on all earlier tails of this packet}\}.
$$
Its dimension is $d-h+1$, and its restriction to the core coordinates is injective, since the core contains at least $d$ coordinates. Dividing by $\tau^{h-P(q-h)}$ gives the products with middle combinations $\sum_{j\ {\rm core}}w_j y_{ij}$ for $w$ in that basis, all at $\beta_h$. Their coefficient vectors are independent and unaffected by the later $\rho$ limit. These are joint limits with zero components at every other receiver. No independence of their projected images has been assumed; the receiver tests below are essential.

All basis operations are permitted separately at each evaluation of the same kernel. Rescalings are performed at nonzero parameters. The limits keep ordinary rows; preceding full-rank pivots are used exactly as in FIRST_GAP. The receiver minors and all full-pivot and overflow opens are taken in the same irreducible original parameter family. Thus after the receiver tests, successive nonzero minors lift to actual rank-one tangent spaces, and the usual integer-minor interpolation applies.

## 3. Receiver accounting and guarded test

Fix receiver $g$. Packets not assigning any derivative there need not be placed. For every other packet reserve a set of its labels containing **both** all derivative evaluations at $g$ and all labels used in any derivative middle support there. For a core combination count all $k$ core labels in this support, whatever the basis. Reserving the entire packet always suffices for this bookkeeping. In particular a core-only token $\ell$ by itself requires core indices $\ell,\ldots,k$, and a tail token $h$ by itself requires the $k$ core indices and tails $h,\ldots,q$. Take unions for repeated assignments.

Place reserved labels of each packet in distinct slots among $e_g$; different packets may share slots. Slot choices are local to the receiver. In the slot of a reserved label put its ordinary product **once** and all derivatives at this evaluation assigned to $g$. A support-only label still costs one ordinary product. Denote by $s$ the total number of reserved labels, $D$ the number of delivered derivatives at $g$, and $l_v$ the resulting number of products in slot $v$, so $\sum l_v=s+D$. Require
$$
                 D\ge X_g,\qquad l_v\le K_g.
$$
For the guarded test add a guard of $k-(d-h+1)$ in the slot of tail $h$ if $\beta_h=g$, replacing its $d-h+1$ combinations by their whole $k$-column support in the capacity count only. Let $G_v$ be the sum of guards in slot $v$, $G=\sum G_v$. Sufficient additional conditions are
$$
 l_v+G_v\le K_g\quad\text{for all }v,\qquad
 G=0\quad\text{or}\quad N_g-s\ge G+K_g-1.
$$
Guards never count as delivered derivatives. The second condition ensures completion by exterior ordinary labels not reserved here. For pure packets $G=0$ and only actual loads matter.

**Proof.** For this receiver fix generic middle data. Every set of at most $K_g$ distinct exterior middle columns projects independently on a common open, by the freeness of the raw labels outside $g$. Specialize $Q_g z$ of each reserved label to its assigned slot coordinate. Within a slot each packet contributes at most one evaluation; the pure labels, its ordinary label and any combination support there are disjoint, as are different packets. Thus the charged support bound and the independent coefficient vectors of §2 prove that the slot span $U_v$ has dimension exactly $l_v$.

Write $K=K_g$, $u=N_g-s$, $r=K e_g-s-D$. Here $0\le r\le u$. The $u$ unused exterior ordinary labels must span the residual direct sum of dimensions $K-l_v$. Their $Q_g z_\ell$ are free, since they are exterior and unreserved; we make **no** independence assumption about their middle labels relative to the kernels. With $y'_\ell=P_g y_\ell$ fixed, the possible product images for one unused label form the subspace
$$
             V_\ell=\bigoplus_v (\langle y'_\ell\rangle+U_v)/U_v.
$$
For a set $H$ of $m$ unused labels, if $m\ge K$ the corresponding subspaces sum to the whole residual space by full spark. If $m<K$, the sum has dimension at least
$$
  \sum_v\min(m,K-l_v-G_v)\ \ge\ \min(m,r-G),
$$
because the unused labels are disjoint from all guarded supports and any $K$ or fewer distinct projected labels are independent. In either case the dimension is at least $m-u+r$: this follows from $u\ge r$ when $G=0$, and from $m\le K-1\le u-G$ in the second case when $G>0$.

For clarity, these cuts suffice: add the same auxiliary $(u-r)$-space to every $V_\ell$. Every subfamily now spans at least its cardinality, hence has independent representatives. To see the latter assertion, induct on the number of spaces: split off any nonempty proper tight family, solve it and then the remaining family in the quotient by its span. If there is no such tight family, take a nonzero representative of one space and solve the rest in its one-dimensional quotient; all proper cuts had a spare dimension. Empty and single families are immediate. Projecting back from the auxiliary space gives representatives spanning at least $r$ dimensions, as required. They are realized by actual choices of the free third columns. This proves the receiver minor.

## 4. Unguarded test by reverse cyclic conditioning

The two guard conditions of §3 can both be omitted if
$$
           M_{i+1}\ge K_g
$$
for every donor $i$ sending **core combinations** to $g$. No condition is needed on donors sending only pure products. In particular this is automatic for balanced counts (all $M_i$ differ by at most one), since $M_i+M_{i+1}=b+d_i\ge b+1$ at an active source and $M_g\ge M_i-1$. The reservation rule, actual slot capacities and $D\ge X_g$ still apply.

**Proof.** First assign $K_g e_g-s-D$ additional unreserved exterior ordinary labels to fill the spare actual capacities, any distinct ones in any slots. There are enough by $D\ge X_g$. Each exterior third factor used in this test can be specialized to its indicated slot after $Q_g$, independently of other exterior labels. In each slot the local coefficient vectors belonging to any one donor are independent in its $M_i$ label coordinates: distinct pure indices and combination supports are disjoint, and §2 gives independence inside each combination list. An ordinary label added at this step belongs to none of the reserved supports.

Fix $Y_g$ and $Y_{g-1}$ generically. Process the exterior donors in order $g-2,g-3,\ldots,g+1$ modulo the cycle. At the step for $i$, its successor $i+1$ has already been fixed. If there are no combinations from $i$ at $g$, all its used coefficient vectors are fixed coordinate vectors and $P_gY_i$ is freely variable. Otherwise $P_g$ maps the span of $Y_{i+1}$ onto the whole $K_g$-space, since $M_{i+1}\ge K_g$ and the successor data are generic. Indeed the required surjectivity is a nonempty open on the previously fixed successor, which can be imposed along with the earlier rank tests. Therefore, after fixing a generic value of $F_i=P_{i+1}Y_i$, one can still vary $P_gY_i$ freely: add arbitrary columns in $\operatorname{im}Y_{i+1}=\ker P_{i+1}$. This leaves $F_i$, $W_i$ and its chosen coefficient bases unchanged.

In either case, for each slot the independent coefficient list can map to independent vectors modulo the already placed products, because the actual slot capacity holds. Each slot gives a nonempty rank open in the same free projected matrix, and these finitely many opens intersect. Full column rank of $Y_i$, and the successor condition for the next step if needed, may be imposed at the same time: the current tests define nonempty opens in raw $Y_i$ (use a rational kernel chart for generic $F_i$), and the latter conditions separately hold generically there. Varying $Y_i$ changes no earlier list, since a list uses only its own and successor middle data, besides $Y_g$. This proves the induction.

Thus all slot ranks hold in the receiver test. Different receivers need not use compatible slot specializations or the same order of fixing labels: each proves a nonzero rank minor on the original raw data, and the common open argument of §2 gives their simultaneous conclusion. This test is separate from the guarded test and does not charge a combination as if it consisted of independent, freely chosen middle vectors.
