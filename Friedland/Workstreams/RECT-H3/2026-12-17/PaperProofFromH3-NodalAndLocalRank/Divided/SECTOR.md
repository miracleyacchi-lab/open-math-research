# Genuine many-recipient derivative clusters and the near-diagonal sector

**M.** Let $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $t=c-L>0$, and $R=\lceil abc/(L+c)\rceil$. Write $m=\lfloor R/a\rfloor$, $D=2m-b$. We prove H3, including the bounded integer-grid witness, if
$$ a\ge 200000,\qquad b\ge 100000(a+t),\qquad D\ge32. \tag{1} $$
The last hypothesis is automatic for $t\ge100$ in this sector. In particular for every fixed $K_0>0$, along strict sequences $a\to\infty,\ b/a\to\infty$, all gaps $100\le t\le K_0 b/a$ are covered eventually. There is no integrality condition on the mean owner count, no upper gap in terms of a alone, and no critical-slack lower bound. The numerical constants are conservative. This is not an unrestricted H3 proof.

The main structural results, §§1–3, apply more generally. The global source pattern is one Hamilton cycle of *full* receivers; this is a real restriction. In return a source can send whole packets of $d_h$ derivatives per label to arbitrarily many different partial receivers. Their local-to-global realization is proved, not inferred from the integer allocation. In the main regime all packet sizes grow freely. Some bounded-size gaps are treated by the separate four-consecutive-owners proof.

## 1. Genuine normalized packet rule

Use the notation and actual double perturbation of SPLIT_GLOBAL.md §2 at commit d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69 under Friedland/Workstreams/RECT-H3/2026-12-16/affine-fiber-and-split-global-ranks. Other inputs are 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §1 (G49A) and 2026-12-15/multi-overlap-token-flags-and-odd-cycle-repair/PROOF.md §2 (G52B) at the same commit, in the same workstream. No new finite computation is needed.

Index the $a$ owners modulo $a$. Use positive integers $M_i<b$ summing to $R$, quotient dimensions $K_i=b-M_i$, and full destinations $i\to i+1$. For the moment assume
$$ M_h\ge K_g \quad\text{for all }h,g,\qquad d_h=M_h+M_{h+1}-b\ge1.$$
At target $g$ let $\ell_g=c-M_g-M_{g-1}>0$ and let $I_g$ be all owners except $g,g-1$. For $g\notin\{h,h+1\}$ choose nonnegative integers $p_{hg}$ with $\sum_g p_{hg}=M_h$. These assign labels, not abstract derivative directions. Assume, whenever $p=p_{hg}>0$, $d=d_h$, $\ell=\ell_g$, that
$$ p\ge3\ell,\qquad \ell\ge d+2. \tag{2} $$
Our sufficient receiver test is
$$ \sum_{h\in I_g}(M_h+d_h p_{hg})\ \ge\ K_g\ell_g \quad\text{for every }g. \tag{3} $$

To prove it, take actual owner middle bases $y_i$ (suppress the owner index $h$), quotient maps $P_j$ with kernels the corresponding own middle spans $U_j$, and arbitrary third vectors $z_i$. In the genuine difference at evaluation $i$ the full slope is $s_i$ in direction $h+1$. Before the partial perturbation the full pivots use $K_{h+1}-1$ rows per label; the remaining $d=M_h-K_{h+1}$ coefficients are represented by
$$ W=\ker(P_{h+1}[y_1\,\cdots\,y_{M_h}]). $$
For generic maps omitting entry $i$ identifies $W$ with the full-normalization kernel, since $P_{h+1}y_i\ne0$. For $w\in W$, use coefficient $w_j/(s_j-s_i)$ on the difference with label $j\ne i$. Its full component is $-w_iP_{h+1}y_i$, canceled by the genuine ordinary row. As in SPLIT_GLOBAL.md, after division by the partial perturbation parameter this gives the components
$$
 \sum_{j\ne i} w_j\frac{v_{jg}-v_{ig}}{s_j-s_i}P_g y_j\otimes z_i\qquad(g\notin\{h,h+1\}).
$$
Own and full-received third labels are removed separately at each target. This argument uses actual row operations, including the preceding radial limit of that manuscript.

Partition the labels at owner $h$ by the assigned target $g_i$. For a new parameter $\epsilon$ set
$$ s_i=\lambda_{g_i}+\epsilon u_i,\qquad
 v_{ig}=\begin{cases}\epsilon v_i&g=g_i,\\0&g\ne g_i.\end{cases} $$
Use distinct $\lambda$ for the different groups and distinct $u_i$ within each group. For nonzero generic $\epsilon$ all full slopes are distinct. In the limit $\epsilon=0$ each cross-group divided difference vanishes. The rows at $i$ are now supported just at $g_i$ and use all $d$ directions, with within-group divided differences $(v_j-v_i)/(u_j-u_i)$. These rows include no artificial derivative at an unassigned target. A diagonal completion is allowed by subtracting the ordinary row. We take the slope limit *after* the two genuine perturbation limits of SPLIT_GLOBAL.md, so poles in a prior pivot operation at the final slope collision cause no loss.

## 2. Simultaneous freedom at one receiver

At a fixed target $g$, the active donor parameters $Y_h=P_g[y_{h1}\,\cdots\,y_{hM_h}]$ and $W_h$ for all $h\in I_g$ can simultaneously be taken generic and independent, with $W_h$ in the ones kernel if desired. In particular one may prove a rank open in these free variables and realize it by actual quotient maps. This needs proof because the full destinations overlap.

Remove $g,g-1$. The ordered exterior owners form the path $g+1,\ldots,g-2$, whose last successor is $g-1$. Fix $P_g$ and $U_g$ first. Give the first owner an independent basis lifting its prescribed generic $Y_h$; a lift exists since $M_h\ge K_g$ and $M_h\le b$. Inductively suppose the basis for $U_h$ is chosen with its prescribed projection, and take the prescribed $d_h$-plane $W_h$ in the ones kernel. Its image $I$ in $U_h$ under the basis has dimension $d_h$ and $P_g|_I$ is injective on a nonempty open when $d_h\le K_g$. In our application this holds by $d_h\ll K_g$; more generally rank $\min(d_h,K_g)$ suffices. Choose $U_{h+1}$ to be the sum of $I$ and a complement of $U_h$ in the ambient middle space. Its dimension is $d_h+b-M_h=M_{h+1}$ and its intersection with $U_h$ is exactly $I$. By adding vectors of $U_h$ to the chosen complement, its projected basis images under $P_g$ can be prescribed freely, since $P_g|_{U_h}$ is onto. Thus $P_g|_{U_{h+1}}$ can be made onto as well, by $M_{h+1}\ge K_g$. If this is another exterior owner, its ordered basis can realize its prescribed generic surjective $Y_{h+1}$: any two surjections of the same source dimension onto the same target differ by precomposition with an isomorphism. Proceed to $g-1$. Finally choose quotient maps with these kernels. Then the full normalization kernel at every exterior source is the prescribed $W_h$. No condition is imposed on the two omitted donors by this single receiver test. Their full-pivot conditions are separate nonempty opens. Projected third labels at this target also vary freely, since the exterior labels do not occur in its removed third space.

All nonempty generic restrictions used here can be imposed after establishing a minor witness: the unconstrained $Y_h$, planes $W_h$ in the ones kernel, and third and slope choices belong to an irreducible parameter space. In particular the sparse choices of a $W_h$ made in §3 need not realize injectivity in this paragraph until perturbed. This establishes nonvanishing for the assigned receiver rank in the actual variables, not just in an auxiliary quotient family.

## 3. Pool through private *middle* columns

Fix $g$ and put $K=K_g$, $\ell=\ell_g$. For each $p=p_{hg}>0$ write $n=d_h+1$, $pn=k\ell+r$, $0\le r<\ell$. The group contains exactly its own ordinary and $d_h$ derivative rows per assigned label. Its projected $Y$ columns are free. Its $W_h$ can specialize to a $d_h$-plane supported on just those $p$ entries in the ones kernel. Thus its actual normalized rank test is precisely G52B with $M=p$, all $p$ evaluation labels used. At middle dimension $k$, it has rank $k\ell$; if $r>0$, at middle dimension $k+1$ it has rank $pn$. Here are the exact gates. We have $k\ge3n$ and
$$ p-\lceil pn/\ell\rceil=\lfloor p(\ell-n)/\ell\rfloor\ge3.$$
For projection to $k$ columns the effective bin length is $\min(p,\lceil k\ell/n\rceil)\ge p-\ell/n\ge 2\ell$. For $k+1$ it is $p$. Thus the original, not augmented, G52B has quotient $q\ge2$, exponent budget $M\ge K_{\rm test}+2$ and $1\le d_h\le K_{\rm test}-2$. This use of G52B is strictly local. If $k>K$ one can simply project a spanning witness from $k$ dimensions to the required smaller dimension.

Allocate $k$ private middle columns per such donor, capping the last as needed if the sum reaches $K$. When fewer than $K$ are consumed, let $u$ be the remaining number. For each positive $r$ also use one arbitrary common middle direction in these $u$ columns. Both private and enlarged rank tests are nonempty opens for the same variables. The residual in the common direction, after projecting onto the private columns, is an $r$-plane in the third space. It can be moved by any element of $\mathrm{GL}(\ell)$ by changing that group's third vectors alone, so it is arbitrary. For the different donors these actions are independent. In the common third coordinates take consecutive cyclic intervals of lengths $r$, concatenated across donors, and in the common middle columns take generic moment-curve directions. No interval repeats a coordinate and each third coordinate appears floor or ceiling of $\sum r/\ell$ times. Hence the common span has dimension $\min(\sum r,u\ell)$. This proves the exact expected combined rank of the active groups. All remaining ordinary-only projected columns can be chosen freely together with their third vectors, independently of the active columns, since the cross-group terms vanished. They increase the rank by one each until full. This proves (3).

The rank tests for the finitely many targets are open in the same actual irreducible parameter family, so they hold simultaneously. Their assigned supports in the collision limit are disjoint across targets. Lift back through the slope and tangent perturbations. Thus the actual critical tangent matrix has row span $abc$. Its nonzero full minor has degree at most $2abc$ and is an integer polynomial, so coordinatewise interpolation gives the official grid witness. It remains to provide the allocation rather than assume it.

## 4. Arithmetic of the full cycle

Under (1) we have $m\ge b/2-1\ge 49000(a+t)$ and $D\le t/2+2/a$ because $R/a< b/2+bt/[2(2L+t)]+1/a$. Hence $D\le t/2$ by integrality and $a\ge200000$. Also $D>bt/(2L+t)-2$, giving $D\ge32$ for $t\ge100$ under the first two bounds of (1).

Write $h=R-am\in[0,a-1]$. Put $M_i=m+u_i$. Repeat the zero-sum list
$$ (-1,-1,0,0,1,1,2,2,-1,-1,-1,-1) $$
exactly $\lfloor a/24\rfloor$ times. Use entries $0,1,2$ on the remaining positions to make total sum $h$, possible since at least $a/2$ positions remain. Every adjacent sum $j$ from $-2$ through $4$ occurs at least $a/25$ times, using only internal edges of the displayed lists. A donor of class $j=u_h+u_{h+1}$ has $d_h=D+j$. All owner sizes lie between $m-1$ and $m+2$, all $M_h\ge K_g$, and
$$ \ell_g=t-D+a-2-u_g-u_{g-1},\qquad d_h+2\le\ell_g\le a+t. $$
The lower bound follows from $2D\le t$ and $a\ge12$.

At target $g$ define the raw demand
$$ x_g=K_g(c-M_g-M_{g-1})-(R-M_g-M_{g-1}). $$
Then
$$ \sum_h M_h d_h-\sum_g x_g=RL-(ab-R)c=\sigma,\qquad 0\le\sigma<L+c. $$
This is direct expansion with the same full cycle on both sides. Put $X_g=x_g$ except add $\sigma$ to one target. We record the uniform estimates
$$ (D-6)m\le X_g\le(D+12)m. \tag{4} $$
Indeed put $\mu=R/a$, $\kappa=b-\mu$, $\delta=2\mu-b$, $\tau=c-2\mu$, $\Delta_i=M_i-\mu$. The equal-mean demand is $\mu\delta-\sigma/a$ since $\mu L-\kappa c=\sigma/a$. The change from it is
$$ -\Delta_g\tau-(\kappa-1-\Delta_g)(\Delta_g+\Delta_{g-1}). $$
Here $|\Delta_i|\le2$, $0<\tau\le a+t+2$, $|\kappa-1-\Delta_g|\le m+1$, $Dm\le\mu\delta\le Dm+2m+D+2$ and $\sigma\le5m$. These imply (4). Overpaying one target is harmless, since the rank target is capped at its dimension.

## 5. Consecutive packet sizes remove the modular obstruction

For class $j$ let $N_j$ be its total number of labels. Let $T=\sum_g X_g=\sum_j(D+j)N_j$. The fractional counts $q^*_{jg}=N_jX_g/T$ have the right row and weighted column sums. Each lies in $[m/50,1.8m]$: use $N_j\ge a(m-1)/25$, $N_j\le a(m+2)$, (4) and $D\ge32$.

Round each of the five rows $j\notin\{0,1\}$ to floors and ceilings preserving its integer sum. Write $W_g$ for the remaining demand in column $g$. We require
$$ Dq_{0g}+(D+1)q_{1g}=W_g. $$
Choose $q_{1g}$ to be the largest integer at most $q^*_{1g}$ congruent to $W_g$ modulo $D$. The shortfall of its row sum from $N_1$ is a nonnegative multiple of $D$ less than $aD$, since $\sum_gW_g=DN_0+(D+1)N_1$. Add $D$ to that many distinct columns in units of $D$. Now the indicated equation defines integral $q_{0g}$ with row sum $N_0$. Each $q_{1g}$ changes by at most $D$ and each $q_{0g}$ by at most $D+1+5(D+4)/D\le D+8$. Consequently
$$ m/100\le q_{jg}\le 2m \tag{5} $$
for all groups, since $D\le t/2$ and $m\ge49000(a+t)$. It remains to divide each row among its real owners, avoiding their full receivers and any small positive clusters.

## 6. Integral sparse transportation with no tiny positive edge

Fix one class, with $n\ge a/25$ donors of sizes $M_i\in[m-1,m+2]$ and $a$ target counts $q_g$ satisfying (5) and the same total $N$. On a circle of circumference $N$ place consecutive target intervals $J_g$ of lengths $q_g$ in arbitrary order. We will place donor intervals $I_i$ consecutively as well, and allow edges whenever the circular distance of the intervals is at most $m$.

First take $n$ provisional donor starting points at equal spacing $N/n$. Give a donor a provisional position only if its distance to both forbidden target intervals (itself and its full receiver) is greater than $4m$. For any donor, at most 50 positions are forbidden: each target and its $4m$ neighborhood have length at most $10m$, and the spacing is at least $m-1$. At any position at most 2404 donors are excluded, since an arc of length $8m$ meets at most $802$ consecutive target intervals by (5), and each target excludes at most two donors. Both numbers are less than $n/2$ by $a\ge200000$. A perfect matching exists by Hall: every nonempty subset of at most half the donors sees at least half the positions; every larger subset sees them all. Use that order for the genuine donor intervals. Their starts differ from the provisional positions by at most $3n\le3a<m$ by the size spread. Their lengths are at most $2m$. Thus every allowed edge avoids both forbidden targets.

We can put a lower bound $p_0=\lfloor m/8192\rfloor$ on **every allowed edge**. Donor degree is at most $402$ since the $m$-neighborhood of a donor interval has length at most $4m$; target degree is at most $10$ by the donor length bound. Subtracting all lower bounds leaves nonnegative margins. For a nonempty set of donors let $U$ be the union of their intervals, $V$ the union of the target intervals they see. The original Hall slack is $S=|V|-|U|$. It is at least $|U_m|-|U|$, where subscript denotes a circular neighborhood. Every donor outside the set with an edge into $V$ has its entire interval in $U_{6m}$: the two edge distances cost at most $2m$, the intervening target length at most $2m$, and the outside donor length at most $2m$. By summing $\min(2r,\text{gap length})$ over the gaps of $U$ one has $|U_{6m}|-|U|\le6(|U_m|-|U|)\le6S$. Hence at most $12S/m$ outside donors have such an edge. The slack lost on subtracting lower bounds is precisely the lower bounds on edges from those outside donors into $V$, at most
$$ (12S/m)\,402\,p_0\le S. $$
Thus every residual Hall inequality holds (the empty set is trivial), and integral bipartite max flow followed by restoration of the lower bounds gives the required integer $p_{hg}$ on this class.

Since $p_0\ge3(a+t)$, (2) holds. All class margins match the weighted counts exactly, so $\sum_h d_h p_{hg}=X_g\ge x_g$. This is (3). The genuine row argument now proves the theorem.

This paper proves the stated near-diagonal sector only. In particular one cannot invoke (2) for arbitrary tiny subgroups or use §2 without a valid simultaneous chain or another incidence proof.
