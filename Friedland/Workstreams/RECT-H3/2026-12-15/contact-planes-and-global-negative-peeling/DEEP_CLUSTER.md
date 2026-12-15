# Inverting negative transfer: clusters around single exceptional labels

This is a paper theorem for strict H3. Use the notation $a,b,c,L,r,E,f,s,t,J,W,\delta$ of the parity-free peeling manuscript of this packet. Put
\[
 Y=E-sL=L-J,\qquad h=\lfloor L/Y\rfloor,\qquad A_0=L-hY.
\]
Assume $s\ge10$, $t=s+1\le a$, $sL<E<f(t)$, and
\[
 Y\ge W,\qquad h\ge2,\qquad A_0\le(h-1)W. \tag{D}
\]
Then H3 holds without parity, gcd or exact-budget restrictions. The theorem does **not** impose $J-R\le qW$ or $J-R\le(q+1)W$. For $h\ge3$ it applies to arbitrarily large negative budget relative to $W$ and to arbitrarily many targets of a single high group. In particular the gate on $A_0$ is automatic for $W\le Y\le(h-1)W$. The proof uses the exterior-label and normalized-star techniques of the accompanying parity-free peeling proof, not its budget gate.

## 1. Construction and exact column budget

Let $v=r-sc=(cY+\sigma)/L$, $\sigma=rL-cE\ge0$, and $v'=\lceil cY/L\rceil\le v$. Place $s$ labels on each of the $c$ coordinate slices, called owners. This leaves $v$ exceptional labels. Each exceptional label used below has third vector the **sum** of all coordinate vectors in its cluster. The unused $v-v'$ labels need supply only their radial arms (choose any third vectors). In quotient $V$ by all genuine radial products, the dual test at an owner $i$ is a matrix $F_i$ killing both spans of its $s$ marks, with $\kappa=E-f(s)=Y+W$ initial degrees of freedom. The exceptional label $e$ of a cluster requires that $\sum F_i$ over the cluster annihilate the two arms at $e$. This supplies up to $L$ conditions, not $L$ freely prescribed directions. Each owner can separately direct $W$ ordinary ordered crosses from its $s$ marks by the descending star perturbation in the parity-free manuscript. This is also a literal broadcast by a high group: designate one cluster member and adjoin its exceptional label, with nonzero coefficients toward the other targets. There is no reuse of a relation.

If $c\le hv'$, split the owners into $v'$ nonempty clusters of sizes at most $h$ (as $v'\le c$). Send every ordinary packet to the next owner in a global cycle. Each cluster of size $k$ has sum of residuals $kY\le L$. No shared stars are necessary in this case.

Otherwise take $v'$ clusters of sizes $h,h+1$, possible since $c\le(h+1)v'$. A cluster of size $k$ requires
\[
 C_k=k\kappa-L,\quad C_h=hW-A_0\in[W,hW],\quad
 C_{h+1}=(h+1)W+Y-A_0.
\]
Their total $c\kappa-v'L\le cW$. For size $h$, write $C_h=nW+d$ with $0\le d<W$, $n\ge1$: one owner takes $W+d$, another $n-1$ owners take $W$ each and all others zero. For size $h+1$, one takes $W+Y-A_0$ and all others $W$. Thus every positive ordinary demand is in $[W,\kappa]$, with at most one odd demand per cluster. Denote the chosen demands by $P_i$ and $d_i=\kappa-P_i\ge0$. In the cyclic case use $P_i=W$ instead. In both cases
\[
 \sum_{\text{cluster}}d_i\le L.
\]

## 2. Shared stars and cleanliness at cluster scale

Only the noncyclic case requires this paragraph. Round one odd demand up if the count is odd, ignoring the extra column in all geometric counts. Subtract three from each of the remaining $2d$ odd demands; their owners are called endpoints. Reserve $d$ weight-three shared stars as in the parity-free proof. Tile the even positive lists in **cluster order** with $d$ packets of length $W-6$ and the others of length $W$. Use a short packet at the first template start in each new cluster until all $d$ are placed, full ones otherwise. No positive demand and hence no cluster has length below $W-2$, so no two consecutive clusters are skipped and each template meets at most two positive demands. At most one short starts in each cluster. Thus at most two short templates meet any cluster. Match endpoints in pairs to short templates avoiding every cluster the template feeds. This is precisely the two-copy Hall proof in the parity-free manuscript, since each cluster has at most one endpoint. For $d=1,2$ order four non-endpoint clusters first (there are enough since $v'\ge cY/L>Y/2\ge45$), retaining the same rule.

Assign templates bijectively to actual owners. Forbid any owner to send ordinary tests to itself; for each paired cluster pair forbid both endpoint owners to send ordinary tests into either cluster, and forbid the shared star's source from belonging to either cluster. A short template already has no ordinary destination in either cluster of its linked pair. These are the required cleanliness properties. Each template excludes at most $2+4+2(h+1)=2h+8$ sources. A cluster of length at most $(h+1)W+Y+1$ meets at most $h+4+Y/W$ templates (interior ones have total length at least $(m-2)W-6$ and endpoints contribute at least four for $m\ge2$). Thus each actual source is forbidden by at most $2(h+4+Y/W)+1$ templates, since if it is an endpoint, self-exclusion is already counted. Hall applies as
\[
 c>L/2\ge hY/2>4h+17+2Y/W
\]
for $h\ge2$, $Y\ge W\ge90$. Every template has a real two-way split by the weight-three deletion trick. A single owner receives ordinary tests from at most $4+Y/W$ groups by the same interior estimate and its length at most $W+Y+1$. These estimates also hold in the cyclic case.

Use the true crossed differences with third perturbations of the form $\epsilon\eta^{s-p}$ and target vectors equal to coordinate vectors, or sums of two for shared stars. Ordinary tests and shared-star tests are limits of divided genuine columns; exceptional labels have the fixed vectors specified in §1. We next prove their simultaneous rank.

## 3. Specialization and the exceptional restriction

For a coupled pair of clusters, normalize the shared star exactly as in the parity-free proof, using centre $j$ with $x_j=x_\alpha+\tau z$, $y_j=y_\beta+\tau w$, where $\alpha,\beta$ are in the two endpoint groups. Divide only the respective endpoint matrices' radial equations at $j$ by $\tau$. For all other matrices of both clusters keep the unscaled equation $F_i(x_\alpha,y_\beta)=0$ in the limit. At zero the shared tests separate into three scalar tests per endpoint, so it suffices to verify each cluster separately there. No other cluster need be specialized in proving this open condition. For an unpaired cluster use generic data directly.

Fix the $k\le h+1$ owner groups of a cluster, their exceptional label $e$, the groups supplying their ordinary tests, and if paired the centre, its three leaves and partner anchor. There are $N$ exterior labels with
\[
 N\ge r-(2h+5+Y/W)s-6
 > ab/3-10b/(s-1)-6.
\]
Indeed $r>ab/3$, $h\le L/Y$, $L\ge2Y$ and $(2h+5+Y/W)s\le5L/(s-1)$. We have $a\ge2s+1$ by NEGATIVE_TRANSFER and $b\ge L/2\ge Y$. Consequently
\[
 N\ge4a-6,\qquad N>L+2ah+b,\qquad
 f(2s)-E=sL-4s^2+2s-Y\ge L+h+2.
\]
For the middle estimate use $2ah\le4ab/W$ and $a(1/3-4/W)>3+10/(s-1)+6/b$ for $s\ge10,a\ge21,b\ge90$. For the last use $L\ge2s(s-1)$, $Y\le L/2$ and $h\le L/W$.

Before the $N$ exterior tests, the space of $F_i$ with its own arms, fixed radials and prescribed $P_i$ scalar tests has dimension $N+d_i$. If it also kills the arms at $e$, the dimension is $N+d_i-(L-2s)$. Indeed, project away its own $s$ marks and optionally $e$. The ordinary crossed entries and fixed radials from their groups are distinct cells in projected rectangles; the special group on an endpoint is the padded $5$-square in the parity-free proof. For an owner other than the endpoint in a paired cluster, the special mark imposes the additional off-diagonal $(\alpha,\beta)$ beside the two genuine diagonals, with the three leaves contributing genuine radials. These also fit in a $5$-square. Both anchors and the star group are outside that owner's ordinary inputs by cleanliness, and the star group is outside the cluster. The projected first dimension is at least $a-s-1\ge s$, and the total second size is at most
\[
 (4+Y/W)s+5\le b-s-1
\]
by $b\ge Y\ge W$ and $s\ge10$. The selected entries are therefore independent, since projected second vectors are jointly independent and each first group is independent. All remaining fixed diagonal products are independently generic after this projection and impose independent scalar tests up to capacity. With or without the extra owner $e$, the dimensions stated above are nonnegative by the bound on $N$. All these finitely many open statements hold simultaneously.

Since $F_i(x_e,y_e)=0$, the restriction
\[
 F_i\longmapsto (F_i(-,y_e),F_i(x_e,-))
 \quad\hbox{lies in}\quad x_e^\perp\oplus y_e^\perp
\]
of dimension $L$. Its image is exactly the direct sum of annihilators of its $s$ own first and second spans within those factors: the dimension drop just proved is $L-2s$. For any two different owners the two images span that whole $L$-space by genericity of their $2s$ marks modulo $e$ ($a,b\ge2s+1$). **Thus the single exceptional condition on a sum of two or more participating matrices costs exactly $L$ parameters before the exterior labels**. This is a rank calculation on the actual bilinear matrices, not an assertion of independent random directions.

## 4. Excluding dependent evaluations

Suppose the cluster kernel survives generically. As in the parity-free proof take a general point of its projectivized kernel bundle and let $I$ be the support of the nonzero $F_i$. All nonzero matrices have rank at least two by the genuine nonspecial radial tests. A singleton support would force the sole matrix to kill its $s$ owners and $e$ in both factors, impossible since $\delta\ge1$ even discarding the single special centre. Hence $|I|\ge2$. The exterior first factors can be fixed generic, with the rank-four quadratic observation available by $N\ge4a-6$. Evaluation ranks and coefficient equalities are uniform over the exterior labels by the irreducibility and permutation argument in UNBOUNDED_DONORS.

If the evaluations $F_i^t x$ for $i\in I$ are independent on those labels, the exterior second factors cost $|I|N$. By §3 the projective dimension relative to the base is at most
\[
 \sum_{i\in I}(N+d_i)-L-1-|I|N\le-1.
\]
Otherwise choose a minimal dependent set of $m\ge2$ evaluations, the same set at every exterior label. Each evaluation is nonzero by symmetry and spanning. All coefficients of its projective relation are nonzero. In the following upper bounds discard the exceptional sum constraint and all matrices outside this set, retaining the individual fixed tests. Each exterior second factor now costs $m-1$.

If the ratios are constant, spanning yields a linear dependence of the matrices. Express one matrix using the others with $m-1$ parameters. For one basis matrix this prescribes its rows and columns on a second owner set as well as its own. Its homogeneous freedom, ignoring the centre radial if paired, is at most
\[
 [N+E-f(2s)+1]_+\le N-L-h-1.
\]
Indeed after projection away the $2s$ marks all remaining genuine fixed radial pairs are generic up to capacity. For the other $m-2$ basis matrices count $N+d_i$ each. Since $\sum d_i\le L$ and $m-1\le h$, after projectivizing and charging $(m-1)N$ this is strictly negative.

If a ratio varies, it is pairwise distinct by symmetry. Use the two corresponding weighted evaluation spaces of dimension $g=a-s$ as in §5 of the parity-free proof: their intersection has dimension at most one by the rank-four quadratic argument. On $2g-1$ positions of full joint rank their intersection is one, and the homogeneous weighted matrix images have intersection dimension $b-2s$. Count the other $m-2$ matrices freely subject to their individual fixed tests, the $(m-1)(2g-1)$ projective coefficients on the selected positions, and at most $b-2s$ parameters for the remaining two. After charging the second factors the relative projective dimension is at most
\[
 -N+L+(m-1)(2g-1)+b-2s-1<0
\]
by the bound of §3. Thus every case is excluded.

This proves zero kernel for the normalized pair and each ordinary cluster. The normalized minor persists at some nonzero $\tau$ and generic data. All these opens coexist on the same actual pair space. As in the parity-free proof the divided crosses, genuine exceptional arms and zeroth owner arms give full rank in the quotient; persistence, radial lifting and integer-grid interpolation finish H3 under (D). This is not a proof when the remaining dimension or arithmetic hypotheses fail.
