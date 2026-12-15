# Beyond the peeled bound: global negative transfer including small bins, without parity

Paper theorem, not a formalization. Use the strict H3 notation and the actual pair-space quotient of NEGATIVE_TRANSFER. The lower size here is $s$ (the user's $t$); $t=s+1$. Write $r=\lceil abc/(L+c)\rceil$ for the critical number of labels. The letter $R$ below denotes only the Euclidean remainder, exactly as in PEELED_TRANSFER.

**Theorem.** Suppose $s\ge30$, $t\le a$, $f(s)<E<f(t)$ and $E>sL$. Set
\[
 J=tL-E,\quad W=s(s-1),\quad H=J-W,\quad
 \delta=f(t)-E,\quad L=qJ+R,\qquad 0\le R<J .
\]
If $G=J-R\le(q+1)W$, then the original H3 conclusion holds. No parity, gcd, exact-ceiling or receiver-count assumptions. Thus the whole extra interval $qW<G\le(q+1)W$ is permitted, including zero residual bins. The case $R=0$ also follows without this bound by CYCLIC_TRANSFER. This theorem is not all of H3.

## 1. Budgets

Here $J=t(t-1)+\delta<L$, $\delta\ge1$, $q\ge1$. We have $2t\le a+1$ by ADJACENT_TRANSFER. Set $\sigma=rL-cE$, $u=tc-r=(cJ-\sigma)/L$. Since $0\le\sigma<L+c$ and $c>b\ge L/2$, we have $(J-3)/2<u\le cJ/L<c$. Use $u$ groups of size $s$ (targets), $c-u$ of size $t$ (high groups). Set
\[
 m=\lceil uR/J\rceil,\quad n=u-m,\quad p=uq+m=\lceil uL/J\rceil\le c.
\]
Use $q$ private high donors for each of the first $m$ targets, $q-1$ for each of the other $n$. This spends $p-u$ donors. Each private donor contributes $H$ at first order by the repeated-weight construction of PEELED_TRANSFER: one exceptional label has weight one, the $s$ others weight zero. The intersection of its exceptional tangent with the repeated sum has dimension $L+f(s)-E=H$; the remaining kernel is precisely the repeated ordinary relations of dimension $W$. Each low group likewise has a packet of $W$ directed ordinary crosses. The residual demand at a target with $l$ private donors is
\[
 P=\kappa_s-lH=L-(l+1)H\ \in\ \{(q+1)W-G,\ qW+R\}.
\]
All demands are nonnegative. Their sum $uL-pH$ is at most $pW$. Pair the odd demands arbitrarily. Each pair gets one shared undirected edge (two directed tests, one net test per side); if a single odd demand remains, round it **up** by one. The resulting ordinary demands $d_i$ are even: subtract one at each paired target, add one at the unmatched odd target. With $B$ pairs, $\sum d_i+2B\le pW$ because the capacity is even.

## 2. A genuine packet with a free unit and two arbitrary pieces

Each size-$s$ packet supports one chosen unit of two directed tests plus two pieces of arbitrary even lengths summing to $T=W-2$. Units may be sent to a single target or to the sum of two target vectors. In half-units the usual ordered stars have sizes $1,\ldots,s-1$. After reserving 1 the subset sums of $2,\ldots,s-1$ fill $[0,T/2]$ except $1,T/2-1$: start with $2,3,4$ and induct by adjoining the next integer (the two translates fill the old interior omissions). For the exceptional split, take two disjoint pairs of labels and all other labels singleton. Give each block a distinct scalar times the direction of the large piece; within each of the two pairs add a further small parameter times the respective direction of its unit to one of its members. Differences across blocks, divided by the scalar difference, specialize to the large direction; within each pair divide by the small parameter. This also proves that the shared edge labels need not occur in any ordinary test **on its own two targets** if the other pieces go elsewhere.

Explicitly, start with the group's basis vector, add $\epsilon$ times the first-order private weight times its target vector (zero for lows and unused highs), and on repeated labels add $\epsilon^2$ times the indicated packet vectors. For ordered stars use $\eta^{s-j}$ times the direction at label $j=0,\ldots,s-1$; for the two-pair version use $\eta$ as the small parameter above. For either orientation of a cross the two genuine arms subtract to its product tensored with the third-vector difference. Divide first by $\epsilon^2$, then by the stated scalar or power of $\eta$. First-order private kernel columns are instead divided by $\epsilon$, so these additions disappear there. The first-order columns may use any complement of the repeated kernel. Thus all columns have regular limits and there is no reuse of source relations.

## 3. Packing without a lower bound on the smaller residual

Use $p$ templates, initially anonymous. Each has one free unit and two pieces totalling $T$. Reserve $B$ free units for the bridges. Give ordinary target $i$ an integer $z_i\in[0,\lceil d_i/W\rceil]$ of the remaining units, so that
\[
 \sum z_i\le p-B,\qquad D_i=d_i-2z_i\ge0,\qquad \sum D_i\le pT .
\]
Indeed the minimum required total is $\max(0,(\sum d_i-pT)/2)$, which is at most $p-B$ and at most $\sum d_i/W$ by $\sum d_i\le pW$. The upper bounds do not exceed $d_i/2$ for positive even $d_i$. Unused units may be ignored.

Call a target tiny if $D_i<T$. If $d_i\ge W$, then $D_i\ge T$: write $d_i=kW+e$, $k\ge1$, $e$ even, and use $e=0$ or $e\ge2$. Thus tiny targets can occur only among the first $m$ and only if $G>qW$. Put $A_0=q+R/W+1$. We give a bounded-incidence algorithm, also allowing demands much smaller than one packet.

While a positive residual is less than $T$ and another is at least $T$, finish the former by one piece and give the complementary piece of that template to the latter. If the last $n$ bins have any residual at least $T$, choose among those with the fewest previous complementary pieces. Otherwise choose any bin with residual at least $T$. This procedure takes at most $u$ steps: each step finishes a target. If only short positive residuals remain, give each a fresh template, ignoring excess. This is possible since $p\ge u$. If only residuals at least $T$ remain, concatenate them and tile by templates, ignoring excess capacity at the end. Each tile meets at most two bins and enough tiles remain by the total volume bound.

Here is the incidence bound. In the presence of tiny bins write $D=G-qW\in[1,W]$, so each initial tiny bin has shortfall at most $D+1$ from $T$ (use $d_i\ge W-D-1$, $z_i\le1$). We have $J/u<3$, $n=\lfloor uG/J\rfloor>0$ and $m/n\le(R+3)/(G-3)$. If a shortfall $x$ meets a large bin of residual $T+y$, the new shortfall there is $(x-y)_+$. Thus the sum of the shortfalls on still active tiny bins, counting initially zero bins only in the upper bound, starts at most $m(D+1)$ and pays for every unit of excess $y$ consumed. In particular every last-list bin no longer of size at least $T$ has consumed at least its full initial excess
\[
 Y=(q-1)T+R-3-2(R+1)/W,
\]
by $d_i\ge qW+R-1$ and the upper bound on $z_i$. For $R\ge16$ we have $Y\ge0.8R$; for $R<16$ and $q\ge2$, $Y\ge T-4$. Also $(D+1)/(G-3)\le(W+1)/(2W-3)<0.51$. In either case
\[
 m(D+1)/(nY)\le0.51(R+3)/Y<4/5.
\]
So at all times more than $n/5$ of the last-list bins remain available. Choosing the least used bounds each bin's number of complementary pieces by $1+5u/n\le6A_0$, by the bound on $m/n$. In the exceptional case $R<16,q=1$, any bin initially has residual at most $W+16=T+18$, and each complementary piece uses at least two, so at most ten such pieces can reach it before it becomes short. This too is at most $6A_0$. Each bin is finished at most once as a small bin or by a final tiling meeting at most $(qW+R+1)/T+2\le2A_0+2$ templates. Thus a target meets at most $10A_0$ templates through the two pieces, and at most $12A_0$ including ordinary free units.

## 4. Clean matching

First place the $B$ shared units on distinct templates, avoiding either endpoint's ordinary pieces. This is greedy: $p-B\ge uq/2>q(J-3)/4>20A_0$, since $A_0/(qJ)\le 2/J+1/W<1/250$. Assign the ordinary free units arbitrarily to remaining slots as counted above.

Assign actual groups to templates injectively, padding to $c$ templates by empty ones. For every ordinary receiving target forbid its own low group and, if paired, its partner's low group as sources. For each bridge forbid both endpoint low groups and all their private high donors. These rules also ensure that neither partner occurs in the other's ordinary graph. A template forbids at most $8+2q$ actual groups. A low source is forbidden at most $24A_0+1$ times, and a high source at most once. Since $c>L/2\ge qJ/2$, the two maximum forbidden degrees sum to less than $c$. Hall follows: small subsets already have enough neighbors from one member, large subsets collectively allow all sources. In particular each bridge's two labels occur in neither endpoint's ordinary graph or private list.

## 5. Simultaneous local rank with a normalized bridge

Use the single-, multi-, unbounded- and varying-ratio incidence proofs as in PEELED_TRANSFER. Details of the changes follow. Write $S$ for a target group and $l$ for its number of private donors. A dual covector $F$ kills the $S$ rows and columns and all radial pairs. Each private high group $T_j$ gives a unique lift $G_j$ vanishing on all radials and satisfying $G_j-d_hF\in K_{\{h\}}$ on its labels, with repeated weights zero and exceptional weight one. The prescribed rows and columns force the $2s$ crosses between the exceptional and repeated labels on $F$; ordinary inputs from this group are disjoint entries inside its repeated set. At a rounded unmatched endpoint discard one excess directed test. At an unpaired endpoint there is no specialization.

For paired targets $P,Q$ with one shared edge $i,k$, take $\alpha\in P,\beta\in Q$, and specialize
\[
 x_i=x_\alpha+\tau u',\qquad y_i=y_\beta+\tau v'.
\]
On each $F$ divide its radial at $i$ by $\tau$, but **do not** divide on the private lifts. At zero the two shared tests separate: on $P$ they give $F(x_k,y_\beta)=0$ and the normalized radial is $F(u',y_\beta)=0$; on $Q$ the desired test is $F(x_\alpha,y_k)=0$ and the normalized radial is $F(x_\alpha,v')=0$. This follows because $F_P$ kills the $\alpha$ row and $F_Q$ the $\beta$ column. All other tests on these two targets are unchanged, by clean matching. On each $G_j$ the specialized radial is $G_j(x_\alpha,y_\beta)=0$. The linear systems with lift variables are regular at zero. Proving their injectivity there proves joint injectivity at nonzero parameters, not merely the ranks of two unrelated private maps.

For one scalar system, fix the $s$ owner labels, $lt$ private labels, all outside ordinary incident labels, and in the paired case three further labels ($i,k,\beta$ on $P$, or $i,k,\alpha$ on $Q$). Let $N$ count remaining exterior labels. Then
\[
 r-N\le s+qt+12A_0s+3\le q(26s+4)+12R/(s-1)\le L-4s .
\]
For $F$ after the owner projections use the usual rectangles of sizes at most $t$, including a bounding rectangle of size three for the special tests: on $P$ use first vectors $x_\beta,x_k,u'$ and second vectors $y_\beta,y_k$ padded by one, and transpose on $Q$. The two ordinary radial entries, normalized radial and desired test are four distinct cells. If $a\ge3s+2$ each rectangle fits half the projected first dimension and the sum of sizes is at most $2(b-s)$, giving the sum-of-squares test of NEGATIVE_TRANSFER. Otherwise $b=L+2-a>L-3s$, so the projected second vectors are jointly independent, and the first vectors independent within groups since $t\le a-s$. Thus the independent prescribed entries give precisely $N+\kappa_s-C$ parameters on $F$, with $C=2sl+P$ (here $P$ means the original numerical demand, including one separated bridge test where applicable). Consequently $\kappa_s-C=l\delta$.

Each $G_j$ has at most $N-\delta$ parameters at fixed $F$ before the exterior tests. Indeed after quotienting out its own private rows and columns the radials at $\alpha,\beta,i$ are three independent cells of a two-by-two rectangle, and all other named radial pairs are independently generic there. The same bound for a homogeneous difference prescribed on **two** private groups is at most $[N+E-f(2t)]_++1$ if $2t\le a$ (discard the one specialized radial), zero otherwise. Rank one for nonzero $F$ is impossible using the $r-1>L$ unaffected generic pairs. If any $G_j$ is proportional to $F$, at least one label in its group is killed separately by $F$ in addition to $S$; these $t$ labels suffice even discarding the specialized radial since $f(t)-E=\delta\ge1$. The same $t$-label argument gives uniqueness of each lift even at the specialization.

For clarity, the exterior incidence estimates have ample slack. Since $r>ab/3$, $a\ge2s+1$, $b\ge J/2$, $N>ab/3-2b>\max(4a-6,2b+4)$, and $\delta<J<L\le2b$. If $2t\le a$, $f(2t)-E=t(L-3t+1)+\delta\ge L+4$. Thus even the possible one lost radial in the preceding two-group bound preserves the proper-span estimate $N-(\kappa_s-C+2)$. For a varying-ratio minimal relation of size $2\le h\le l$ the required difference is
\[
 N-\kappa_s+C+(h-2)\delta-h(2(a-t)-1)-(b-2t)
 \ge ab/3-5b-4ab/J>0
\]
by $h\le q\le2b/J$. More explicitly, exterior-label permutation symmetry and the rank-four quadratic observation of UNBOUNDED_DONORS are unchanged. A one-lift relation would force proportionality. A constant-ratio relation prescribes a basis lift on two private groups as just estimated, excluding that stratum by VARIABLE_RATIOS. For varying ratios the two homogeneous row spaces of dimension $a-t$ are unchanged; charging $h(2(a-t)-1)$ coefficients leaves freedom at most $b-2t$ for the two selected lifts, giving the displayed difference. Independent exterior evaluations cost $l+1$ per exterior label, leaving relative projective dimension $\kappa_s-C-l\delta-1=-1$, also valid for $l=0$. This proves the needed scalar injectivity, including the normalized systems.

Each pair's specialization proves a nonempty open in the original common pair space; different pairs need not use the same specialization. All these opens and the ordinary single-target opens intersect. The regularized tangent columns now span at zero, so a nonzero full minor persists at some nonzero parameters. The original grid interpolation lemma supplies integral factors. This proves the theorem.

## Scope and dependencies

Use the papers at the reviewed snapshot c703cfc34e3274b24fd9f8cbdc486789e953cd23 under Friedland/Workstreams/RECT-H3/2026-12-15: all-equality-and-negative-transfer/{NEGATIVE_TRANSFER,MULTI_NEGATIVE_TRANSFER}.md; non-equality-routing-and-bounded-obstructions/{ADJACENT_TRANSFER,UNBOUNDED_DONORS,VARIABLE_RATIOS,CYCLIC_TRANSFER}.md; diagonal-threshold-and-larger-defect-free-band/PEELED_TRANSFER.md; all-small-positive-offsets/PROOF.md (G16 bridge idea). The proof does not use a conjectural general gluing principle. It does not settle $G>(q+1)W$ or the low-$s$ range not already covered by other results. The finite replay is arithmetic and packet regression only.
