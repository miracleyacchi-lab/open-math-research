# One primary cluster, a repeated eigenslot, and the second half of the first ratio strip

**M.** Throughout $5\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $t=c-L$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$, $\sigma=RL-cE$. The following is sufficient for full genuine tangent rank $abc$ and the H3 integer witness:
$$ b\ge200a,\qquad .45 b\le t\le b-15a-240. \tag{1} $$
In conjunction with the fifth-width and the present first-interior mixed proofs, the diagonal band extends all the way from $1$ through $b-15a-240$ for $b\ge40000a$. The two new interior bands overlap once $b\ge200a+1600$. This theorem does not by itself close the second-ratio seam.

We use the mixed proof's notation, the G67-V/S actual radial difference, and the original normalized cubic-root theorem of the interior-switches-and-wide-diagonal package, at 3036d9ffe739d6f428cc646b8c8020516dc39e04. In particular this is not an invocation of an augmented diagnostic as an actual row. The challenge here is $2d>K$ and $\ell>m/2$ in most of the strip. Splitting into two comparable, isolated clusters need not have enough rank. We use almost all labels as one primary cluster and genuine secondary evaluations whose coincidence at a **single** subspace can be certified.

## 1. A local rank test with repeated and external labels

Let the middle and third dimensions of a test be $K',\ell'$. Let $p$ core labels provide a $d$-plane $W$ of coefficients, middle columns $Y_l$, slopes $s_l$ and values $v_l$. Write $n=d+1$. The tests at a core label $j$ are
$$ Y_j\otimes z_j,\qquad \sum_{l\ne j} w_l\frac{v_l-v_j}{s_l-s_j}Y_l\otimes z_j,\quad w\in W. $$
One external label is allowed, with the same formula but summing over all core labels, and its own $Y_j,s_j,v_j,z_j$. In particular this label is **not** used in the coefficient plane or in any other label's derivative. We may also append $q$ labels with tests $F\otimes z_j$ at a **common** general $n$-plane $F$ independent of the other data. Take all remaining data general, and denote the number of test labels by $P=p+\varepsilon+q$, $\varepsilon\in\{0,1\}$.

**Local lemma.** Assume $K'>n\ge2,\ p\ge K'+5,\ p-\ell'\ge3q+1$ and $P\le(5/2)\ell'$. The combined rank is $\min(Pn,K'\ell')$.

First restrict to $P'=\min(P,\lceil K'\ell'/n\rceil)$ test labels, discarding common labels first, then the external label and then any surplus core evaluations (but not any of the $p$ core coefficient positions). Thus $P'>\ell'$. If any common labels remain, $v=P'-\ell'\ge3q+1$. The cubic-root proof uses the polynomial part $P_j(x)$ of $H_0(x)/x^{p-j}$, $H_0(x)=\prod_{\rm core}(x-s_l)$, and $Y_l=\sum_j c_j P_j(s_l)$. It extracts the coefficient at each distinct marker $u\ge3$ using the interpolation weights supported just on the $p$ core positions. For $v_l=s_l^4-s_l$ the marker vector at any test slope $s$ is exactly
$$ (s^3-1)c_u+s^2 c_{u-1}+s c_{u-2}+c_{u-3}. \tag{2} $$
This identity holds for the external test too: the divided difference is a polynomial in the core variable with coefficients in $s$, and the same extraction applies. Its independent ordinary row can be specialized to $\sum c_jP_j(s)$. At a core point use the ordinary row to complete the diagonal. Thus the interpolation never requires $P'$ coefficient positions: it requires only enough core positions for the highest marker. For the moment also model each common label by a formal evaluation of (2) plus the same ordinary prescription. We will arrange identical limiting middle tests for them.

Use the cubic-root notation $k_0=\lfloor\ell'/v\rfloor$, $w=\ell'-k_0v$, working middle dimension $K''=\min(K',n+\lceil nv/\ell'\rceil)$ and $s_0=K''-n$. When $K''<K'$ the needed rank is row rank and the witness embeds. The run lengths are
$$
 r_j=\lfloor j\ell'/v\rfloor-\lfloor(j-1)\ell'/v\rfloor\ (j<s_0),\qquad
 r_{s_0}=d-\lfloor(s_0-1)\ell'/v\rfloor\ge0 .
$$
For $k_0\ge1$ use the cited proof directly, including its last-run-zero provision. The core budget is at most $K''+3$. For completeness we extend its recurrence to $k_0=0$, not covered there. This small extension is needed to avoid a gap at the half-strip.

### The case $k_0=0$

Now $w=\ell'$, $v\le(3/2)\ell'$, and successive prefix lengths are $0$ or $1$, with no two consecutive zero lengths in the prefix. Use the same simultaneous eigenbasis for a diagonalizable invertible operator $D_0$ and a commuting $T$ with $T^3=I$, on dimension $P'$. Slopes are $s_l=\tau_l-\epsilon/(3D_{0,l})+O(\epsilon^2)$ with $\tau_l^3=1$ and $T_l=\tau_l^{-1}$, distinct at nonzero parameter. For the third coordinates each middle variable gives a vector in $\ker N$ of dimension $\ell'$ as in that proof. Use a seed coordinate, $d$ marker coordinates, one new reset coordinate for each later run and one extra ordinary coordinate, total $K''$. In exponent positions 0 to 3 put the ordinary polynomial specified below in the $P_j$ basis, leave positions 4,5 zero. Starting at position 6 put the seed, the successive marker coordinates and the resets in run order, with a reset before every run after the first. Every such coefficient has scale $\epsilon^{d+1-j}$, where $j$ is the number of markers already written **including** the current one if a marker. This costs $6+K''-1=K''+5$ positions. Unused positions are zero. All high positions vanish in the ordinary limit.

At marker $j$ divide (2) by $\epsilon^{d+2-j}\tau_l^2$. It forces the new endpoint to be $D_0$ times the preceding state. Before the first marker of a later run, the incoming state is $X_{\rm reset}+T X_{\rm prev}$ with $X_{\rm prev}$ the preceding endpoint. If an intervening run has zero length, the incoming state is
$X_{\rm reset}+T X_{\rm zero\ reset}+T^2 X_{\rm prev}$,
because the third previous coefficient in (2) is now at the same scale. A zero first run uses the seed in place of its reset. No longer sequence is needed before a marker. Thus for each run with state $Z_j$ the endpoint is $D_0^{r_j}Z_j$, with a zero-length run taking its incoming state as endpoint. To impose the terminal equation, let $b_0$ be the number of trailing zero runs, at most two. Write the final endpoint as
$E_*=X_0+T X_1+\cdots+T^{b_0}X_{b_0}$,
using the resets from last to first then the last marker. The ordinary polynomial in the low positions is
$$ x^{b_0+1}e_{\rm extra}+\sum_{i=0}^{b_0} x^{b_0-i}e_{X_i}. $$
In the limit it gives $X_{\rm extra}=-T E_*$ as required. As all coordinate variables belong to $\ker N$, the state system is exactly
$$
 NZ_1=0,\quad ND_0^iZ_j=0\ (1\le i\le r_j),\qquad
 NZ_{j+1}=NTD_0^{r_j}Z_j,\quad NTD_0^{r_{s_0}}Z_{s_0}=0. \tag{3}
$$
The link is used only when a successor exists. In particular the zero-run reset is not an additional independent parameter once its incoming state and predecessor are fixed.

For the shift construction there is now only one $v$-block and one $w$-block. Put $h_0=v-w\in[1,v/3]$ and let $J$ include the last $w$ coordinates. Take $D_0=\operatorname{diag}(\lambda I_v,\lambda_* I_w)$ with distinct nonzero scalars and $N(x,y)=x+Jy$. Color the directed shift $l\mapsto l+w\bmod v$ (slots $1,\ldots,v$) by colors $1,*$. All edges touching the first $h_0$ entries have color 1. They form successive pairs
$$ h_0+l\longrightarrow l\longrightarrow w+l\quad(1\le l\le h_0). $$
Pairs are separated by at least one other edge because $3h_0\le v$. Between pairs alternate starting and ending with $*$, allowing two adjacent $*$ when necessary. Thus each color gives paths of length at most two; the $*$ edges are internal to the last $w$ entries. Every shift cycle meets the first $h_0$ slots since its step is $-h_0$ modulo $v$. Let $B_1,B_*$ be the partial shifts on their respective blocks, and use block operators $T_i=\Delta_i+\xi^{-1}B_i$ with diagonal cube roots distinct along each path, as in the original cubic-root proof. These are diagonalizable of cube one. Rescale the states $Z_j=\xi^{1-j}\widetilde Z_j$. At $\xi=0$ the transition and terminal $NT$ become $C(x,y)=B_1 x+J B_* y$.

For a zero-length run with input $h=NZ$ we have $x=h-Jy$. With $y=0$ the first $h_0$ input entries shift onto the last $h_0$ outputs. The free $y$ shifts onto the first $w$ outputs, with signs depending on color. For length one the equation $\lambda x+\lambda_* Jy=0$ forces $h$ to be supported on the last $w$ entries, determines $x,y$ there as nonzero multiples of $h$, and $CD_0Z$ is an invertible weighted shift to the first $w$ entries. Length at least two forces zero. These are exactly the prefix transitions of the cited proof: after $j<s_0$ runs the possible outputs are the first $u_j=jw\bmod v$ coordinates with unique histories. At the final run of length zero with previous width $u$, the terminal nullity is $[u+w-v]_+$; for any positive length it is zero by the injective output or vanishing state. Hence the nullity is $[s_0\ell'-nv]_+$, by $s_0\ell'-nv=u+\ell'-(r_{s_0}+1)v$. This proves the same expected rank.

### Repeated eigenslot

In both cases the first $v$-block has scalar $D_0$ and a diagonalizable $T$ with at most three eigenvalues. Therefore at each nonzero shift parameter some simultaneous eigenpair occurs at least $\lceil v/3\rceil$ times. At a fixed parameter where (3) attains its rank (or the original system if $k_0\ge1$), assign the retained common labels to these positions. Their limiting ordinary and normalized marker vectors depend only on the eigenpair, so are identical across them, while the third vectors are individually those of the test. Their common span is at most $n$-dimensional; extend it to an $n$-plane if needed. For that choice of $F$, retain those common tests directly and lift the core and external tests back to nonzero slope parameter by minors. Thus no independence of different $F$'s is necessary. This proves the local lemma by openness. The identical construction applies to a nonempty subset of the common labels after deleting the rest, using its own $P$.

## 2. Exact routing and the scales

Use the cyclic balanced $M_i=m+u_i$, $K_i=b-M_i$, $D=2m-b$, $d_i=D+u_i+u_{i+1}$, $\ell_g=c-M_g-M_{g-1}$, $N_g=R-M_g-M_{g-1}$, $S_i=M_i d_i$ and $X_g=K_g\ell_g-N_g+\sigma_g$ from the first-interior mixed proof §1. The main destination is $A=i+2$, the secondary $B=i+3$, the full one $i+1$. The cyclic sums $C_i-C_{i-1}=S_i-X_{i+2}$ have range at most $2b+t+6a$ by that prefix calculation. Put
$$ y_i=C_i-\min C+\lambda,\qquad 0\le\lambda\le a. $$
Write $r=t/b$, and $k=4a+45$ for a reserve used at each target. The bounds $bt/(2L+t)-2<D<bt/(2L+t)+2/a$ give
$$
 D>.18b,\quad m\ge.59b,\quad m-2D\ge (b-t)/(2+r)-.6\ge5a+79,\quad
 rm-.6\le \ell_g\le rm+1.5a+1 . \tag{4}
$$
Indeed $r\ge.45,\ b\ge1000,\ 2L\le2.01b$, $m-2D=(b-3D)/2$ and $\ell_g-rm=t-(1+r/2)D-rb/2+a-2-u_g-u_{g-1}$. Since $D>a$, choose $\lambda$ avoiding the zero residue modulo $d_i$ for every $y_i$. Then
$$
 y_i=q_i d_i+r_i,\qquad 0\le q_i\le17,\qquad 1\le r_i<d_i .
$$
Here $y_i\le 3b+7a$ and $d_i>.18b$. Send $q_i$ entire exceptional evaluations and $r_i$ of the directions at one further, mixed evaluation to $B$. Keep $p_i=M_i-q_i-1$ core evaluations and the other $d_i-r_i$ mixed directions at $A$. Exactly $X_g$ derivatives arrive at every $g$ by the difference equation. All are in addition to $N_g$ exterior ordinary tests.

For later use, uniformly for all owners and targets, (4) gives
$$
 p_i\ge2d_i+k,\quad K_g-k>d_i+1,\quad p_i\ge K_g+5,\quad
 p_i-\ell_g\ge52,\quad \ell_g-d_i\ge60 . \tag{5}
$$
For the third bound use $p_i-K_g\ge D-18$, for the fourth use $(1-r)m\ge(b-t)/2$, and for the last use $t-2D\ge br^2/(2+r)-.8$. Also for $0\le j'\le18$,
$$
 \ell_g-j'\ge .45m-18.6\ge .418m,\qquad
 p_i+1+17\le m+18\le(5/2)(\ell_g-j') .
$$
The last two lines hold since $m\ge590$. These estimates verify the local lemma for all its uses below, including $K'=K_g-s$, $0\le s\le k$, and $\ell'=\ell_g-j'$.

## 3. A genuinely singular secondary slope

Write $\mathcal B$ for the middle space, $U_i\subset\mathcal B$ for independent general $M_i$-planes and $P_i:\mathcal B\to V_i$ for surjections with those kernels. At source $i$ put
$$ W^{\rm phys}=U_i\cap U_{i+1},\qquad T^{\rm phys}=U_i\cap U_{i+3}. $$
They are disjoint for general choices by (5), of dimensions $d=d_i$ and $t'=M_i+M_{i+3}-b\ge d_i-1$. Denote the $p=p_i$ regular coordinates by the core, the mixed label by $*$, and the $q_i$ other exceptional labels by whole labels. All local notation here suppresses $i$.

Choose pairwise distinct core slopes $s_l$ and two further distinct values $s_*,s_0$. The mixed slope is $s_*$; take distinct whole-label slopes approaching $s_0$ in a **last** limit. Use the diagonal maps on the core
$$ D_*=\operatorname{diag}((s_l-s_*)^{-1}),\qquad D_0=\operatorname{diag}((s_l-s_0)^{-1}). $$
Choose a generic $d$-plane $W$ supported on the core and a generic $(d-r_i)$-plane $W'\subset W$. The spaces $W,D_*W,D_0W$ are pairwise disjoint; each pair remains direct after adding any at most $k$ core coordinate axes. This follows from $p\ge2d+k$: for any chosen axes take $W$ spanned by sums on $d$ disjoint pairs of other positions. The three diagonal ratios are nonconstant and injective on the prescribed distinct slopes. Each required determinant thus holds generically. A simultaneous direct sum of all three planes is not asserted.

Use a middle basis $\Psi:\mathbf C^{M_i}\to U_i$ satisfying
$$ \Psi W=W^{\rm phys},\qquad \Psi D_* W'\subset T^{\rm phys}. \tag{6} $$
Such bases exist by disjointness and the dimension inequalities. Require
$$
 \operatorname{rank}(P_B\Psi D_*|_W)=r_i,\qquad
 \operatorname{rank}(P_B\Psi D_0|_W)=d_i . \tag{7}
$$
These are nonempty opens over (6): take the inverse image of $T^{\rm phys}$ to be a general $t'$-plane containing $D_*W'$. It intersects $D_*W$ exactly there, misses $W$ and $D_0W$ by the dimension bounds, and the resulting disjoint pair with $W$ is carried to $T^{\rm phys},W^{\rm phys}$ by an isomorphism. The total parameter family is irreducible on the stated rank charts: it is built from the open quotient choices, ordinary slope and flag parameters, the marked subspace embeddings of (6), and the open set of invertible linear extensions. The genericity of these spaces is used only for nonempty opens.

Use now the actual rows (6) of the first-interior proof, obtained by G67-V/S with full slopes $s_l$ at $i+1$. No column maps to zero at the full target since the full kernel $W$ contains no coordinate line. In those divided differences take arbitrary velocities $v_l$ at $A$ on the core and mixed label (anything on whole labels). At $B$ take zero on the core and $\eta^{-1}$ at every exceptional label. Other partial velocities are zero. These are used after the usual radial and partial-slope perturbations, taking $\eta\to0$ only after their limits. Because all coefficient vectors in $W$ vanish off the core, every core evaluation has only its local primary component, with no secondary leakage. At the mixed label the secondary term is $-\eta^{-1}P_B\Psi D_* w$; choose a complement of $W'$ in $W$ and multiply those rows by $\eta$, obtaining the $r_i$ directions at $B$. For $w\in W'$ the secondary term vanishes identically, leaving the genuine external primary tests with the core divided differences at $s_*$. For whole labels multiply all their rows by $\eta$ and then take the final slope collision at $s_0$. This gives the **same** $d_i$-plane $P_B\Psi D_0W$ at each of them, with their own third vectors. The ordinary rows at all exterior targets remain. Thus the exact counts have disjoint supports at the receivers.

## 4. Realizing all the required data at one target

Fix $g$, $K=K_g$, $\ell=\ell_g$, $P=P_g$, $V=V_g$. The active primary owner is $i=g-2$, and the active secondary owner $j=g-3=i-1$. Own and full incoming labels project out as before, and all exterior third labels vary freely. We prove the following simultaneous generic freedoms in the same family of §3:
* At $i$, core $Y=P\Psi_i$, slopes, velocities and $W,W'$ are free in the primary formula; all exceptional ordinary vectors can be general independently of them.
* At $j$, the two planes $P\Psi_j D_0 W$ and $P\Psi_j D_* W$ are jointly general of dimensions $d_j,r_j$ and independent of all primary data, with the exceptional ordinary vectors general independently.
* In addition, for **any specified** set of at most $k$ remaining ordinary-only columns, their projections can be general and independent of these tests.

To verify the first point, fix $P,U_i$ with $P|_{U_i}$ onto. Choose an arbitrary general basis $\Psi_i$; hence $P\Psi_i$ is a general surjection, independent of the coefficient parameters. Choose a general $t'$-plane in label coordinates containing $D_*W'$ as above, and use its image and $\Psi_i W$ as the two prescribed intersections with $U_{i+3},U_{i+1}$. Given $U_i$, these intersections are a general disjoint pair in $U_i$ by the transitive action of its basis group. Extend to general $U_{i+3},U_{i+1}$ with precisely those intersections (choose complements over $\mathcal B/U_i$). Their joint marginal is therefore general as in the original quotient family. Here and below "general" means a dominant chart, not a claim about independence of random samples.

For $j$ use its own general coefficient parameters and take an arbitrary general map $Y^B:\mathbf C^{M_j}\to V$ annihilating $D_*W'$. Its kernel has dimension $M_j-K$, just the dimension of $T^{\rm phys}$ for $j$. On $W$ it is injective. On $D_0W$ and $D_*W/W'$ (meaning the quotient of $D_*W$ by $D_*W'$) its images have dimensions $d_j,r_j$ and are independent general planes, since these domains are disjoint in the quotient. This holds jointly with prescribed core axes numbering at most $k$, by the pairwise property in §3, and with every exceptional ordinary vector. Choose the physical intersection $U_j\cap U_i$ as a general $d_j$-plane in $U_i$ projecting onto $Y^B W$; this is an unrestricted general plane marginally since $Y^B W$ is general and $P|_{U_i}$ is onto. Now choose $U_j$ general over this intersection, and lift $Y^B$ to a basis $\Psi_j$ of $U_j$ carrying $W$ isomorphically onto $U_j\cap U_i$. This is possible because the latter projection is injective and both full maps are surjections of the same dimensions: extend the specified intertwining isomorphism first on kernels then on a complement of the image already prescribed. It automatically gives (6)–(7), since $B=g$ at $j$. This choice over $U_i$ imposes no additional condition on its previously chosen data. The vertices $j,i,i+1,i+3,g$ are distinct also at $a=5$.

All other exterior donors supply only ordinary tests. Given the already general quotient planes, prescribe the images of any indicated at most $k$ basis columns freely and generically in their own spaces $U_u$: they are independent modulo the two prescribed images in (6), since the indicated coordinate axes are disjoint from $W+D_*W'$ by §3 and $2d_u+k\le M_u$. The open (7) is compatible by irreducibility; projection to $V$ is onto for each such donor. At $i$ the remaining ordinary-only columns are just the whole exceptional ones, already free. At $j$ the same assertion for indicated core columns was proved using $Y^B$. This establishes all three freedoms. For larger subsets it will suffice to use any $k$ of them. The separate nonzero minors can be intersected on this single irreducible parameter space.

## 5. Simultaneous tangent rank with a bounded common-slot loss

Keep the target $g$ and write $p=p_i$, $n=d_i+1$, $q=q_j$, $d'=d_j$, $r'=r_j$. Then $n-2\le d'\le n$. Let $H_0$ be the span of the primary core, its mixed label (including its ordinary row), and the $q$ common whole secondary derivative tests, **not** the latter's ordinary rows. Let $H$ add the $q$ ordinary rows and the secondary mixed slot, which consists of a general $(r'+1)$-plane at a further third vector. Denote the intended sizes by
$$
 h_0=pn+n-r_i+qd',\qquad h=h_0+q+r'+1,\qquad
 h_0^+=(p+1+q)n,\quad \Lambda=h_0^+-h_0=r_i+q(n-d').
$$
The surplus of ambient dimension over $h$ satisfies
$$
 \Delta=K\ell-h=N_g-p-q-2-\sigma_g,\qquad \Delta-\Lambda\ge k. \tag{8}
$$
Indeed $N_g\ge(a-2)m$, $p\le m+1$, $\sigma_g\le(2b+2a+t)/a+1\le1.2m+3$, so $\Delta\ge.8m-23$. By (4), $r_i\le m/2+2$ and $q(n-d')\le34$. Hence $\Delta-\Lambda\ge .3m-59\ge4a+45$. Also
$$
 K\ell-pn\le(a-2)(m+1)+(q+2)(m/2+3)+q+2\le k\ell,
 \tag{9}
$$
using $\Delta\le N_g$, $d_i,d_j\le m/2+2$ and $\ell\ge.418m$.

By §1 the enlarged test with all $n$ primary mixed directions (including the ordinary), and a common $n$-plane in place of the $d'$ whole secondary derivative plane, has full **row** rank $h_0^+$, by (8). Restricting its mixed coefficient space and common plane gives $\dim H_0=h_0$. This uses only actual rank tests with the freedoms in §4: for the lower bound one may choose the common $d'$-plane inside a witnessing $n$-plane and then perturb. We next justify the independent additions to $H_0$ and later $H$.

We use the elementary independent-representatives test: from subspaces $L_j$ one can take $b_j$ jointly independent general vectors in each iff every subset of these subspaces spans at least the sum of its requested counts. To see sufficiency, repeat subspaces according to counts and use induction for one vector each. A proper nonempty tight subset is handled first and then quotiented out. With none, quotient by one nonzero chosen vector in the first space; each remaining nonempty subset had a spare dimension. General choices work by openness. We apply the test in the quotient by the current span.

Choose any $s$ of the $q$ whole secondary third slots, and also the mixed secondary slot or not according as $e=1$ or $0$. Adding their entire middle spaces to $H_0$ yields an increment at least
$$
 \min\{s(K-d')+eK,\ K\ell-h_0-\Lambda\} . \tag{10}
$$
Indeed project out the $s+e$ independent third vectors. The remaining enlarged rank is
$\min((p+1+q-s)n,K(\ell-s-e))$
by §1 with the remaining common labels. Passing to the actual rank loses at most $r_i+(q-s)(n-d')$; adding back $K(s+e)$ and subtracting $h_0$ gives (10). The remaining third vectors are free after projection; the removed slots were not used in the primary coefficient plane. Since $K-d'\ge1$, $K\ge r'+1$, and $K\ell-h_0-\Lambda=\Delta+q+r'+1-\Lambda$, (10) is at least $s+e(r'+1)$. The exceptional ordinary vectors are independent general choices, and the mixed secondary plane is general by §4. The test now proves $\dim H=h$.

There are $N_g-p-q-2\ge\Delta$ remaining ordinary-only rows. Retain any $\Delta$ of them. For each of these columns $Y_l$, its third vector is free, so its subspace of choices is $Y_l\otimes\mathbf C^\ell$. A subset of $s\le k$ such columns has a general $s$-dimensional middle span independent of the earlier tests by §4. Project away this span. Applying the enlarged bound to $H_0$ in dimension $K-s$ and losing at most $\Lambda$, the increment after adding the whole $s$-column span times the third space to $H$ is at least
$$
 \min\{s\ell-q-r'-1,\ \Delta-\Lambda\}\ \ge s \qquad (1\le s\le k) .
$$
The first expression follows from $h-h_0=q+r'+1$; the inequality uses (5), (8) and $q\le17$. For $s=k$ the regular $p$ tests **alone** span the projected space by (9) and §1. Thus the increment is then $\Delta$, which handles all larger subsets too. This verifies the independent-representatives test for the ordinary rows. There is no assumption that an entire secondary projected matrix was unconstrained by its incidence.

At every receiver the full rank condition is therefore a nonempty open on the irreducible actual family. Intersect these finitely many opens. Each limiting derivative row is individually supported at the assigned target, so lifting back through the exceptional-slope collision, $\eta$, the partial perturbation and the radial limit proves full genuine tangent rank $abc$. The nonzero full minor is an integer polynomial of degree at most $2abc$, giving the usual H3 integer-grid witness by coordinatewise interpolation.

**Scope.** This proves (1) in all strict dimensions, including $a=5,6$, without any divisibility or slack hypothesis. It is a mathematical construction, not a finite verification. The upper seam where $K_g-d_i$ is too small for the reserve or repeated eigenslot, and smaller widths outside other known theorems, are not claimed here.
