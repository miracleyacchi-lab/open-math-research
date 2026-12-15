# Parity-free peeling with honest shared stars and negative lifts

Paper proof over $\mathbb C$, not a Lean or checker result. GitHub base c703cfc34e3274b24fd9f8cbdc486789e953cd23; paths below are relative to Friedland/Workstreams/RECT-H3/2026-12-15 at that base. This is a general sufficient theorem, not a universal H3 proof.

**Theorem.** For the strict H3 parameters $4\le a\le b<c<(a-1)(b-1)$ let $L=a+b-2$, $r=\lceil abc/(L+c)\rceil$, $E=ab-r$, $f(i)=i(L-i+1)$. Suppose
\[
 s\ge6,\quad t=s+1\le a,\quad sL<E<f(t),\qquad
 \delta=f(t)-E,\quad J=tL-E,\quad W=s(s-1),\quad H=J-W.
\]
Write $L=qJ+R$, $0\le R<J$ ($R$ is not $r$). If $J-R\le qW$, H3 holds **without any parity or gcd condition or any perfect-budget assumption**. The case $R=0$ already follows without the last inequality from non-equality-routing-and-bounded-obstructions/CYCLIC_TRANSFER.md. We prove $0<R<J$. The numerical gate $J-R\le qW$ is retained in this theorem.

Dependencies: diagonal-threshold-and-larger-defect-free-band/PEELED_TRANSFER.md for the two-order construction and projection notation, all-equality-and-negative-transfer/{NEGATIVE_TRANSFER,MULTI_NEGATIVE_TRANSFER}.md and non-equality-routing-and-bounded-obstructions/{UNBOUNDED_DONORS,VARIABLE_RATIOS}.md for exterior incidence, all-small-positive-offsets/PROOF.md G16 for the idea of normalizing a clean common star. The new point is to implement that normalization **in the presence of negative lifts**, with all shared labels and prescribed rows accounted for. The allocations and estimates below do not use a positive-offset theorem.

## 1. Integer packing

Let $\sigma=rL-cE\in[0,L+c)$, $u=tc-r=(cJ-\sigma)/L$, $v=c-u$. We have $J=s(s+1)+\delta\ge43$, $H=2s+\delta$, $q\ge1$, $u>(J-3)/2\ge20$ since $c>L/2$, and $u<c$. Use $u$ low groups of $s$ labels and $v$ high groups of $t$ labels. Give $\lceil uR/J\rceil$ lows $q$ private highs and the others $q-1$. Their total $\lceil uL/J\rceil-u\le v$. For a low with $l$ assigned highs put
\[
 \kappa_s=E-f(s)=L-H,\qquad P=\kappa_s-lH=L-(l+1)H.
\]
As $l$ varies the demands are $(q+1)W-(J-R)$ and $qW+R$, so $W\le P\le qW+R$. As in PEELED_TRANSFER, $\sum P\le uLW/J\le cW$. Every assigned high gives $H$ first-order conditions, and **all** $c$ groups retain a packet of $W$ second-order ordered crosses.

If the number of odd demands is odd, round one of them up by one; the total still fits by parity. We will ignore one ordinary directed cross there. For the remaining $2d$ odd demands subtract three each and reserve $d$ shared weight-three stars, each spending six directed crosses on two receivers. Each ordinary demand $D$ is now even and
\[
 W-2\le D\le qW+R+1,\qquad
 \sum D\le cW-6d.
\]
Tile the concatenated demands by $d$ short templates of length $W-6$ and $c-d$ full ones of length $W$, leaving a possibly unused tail. Each template meets at most two receivers: endpoints have positive even lengths if used and an interior receiver would take at least $W-2$ more. Arrange that each receiver contains at most one start of a short template. To do this, until all short ones have been placed, use a short one at the first template start in each new receiver, and full ones at subsequent starts there. At most one receiver can be skipped between successive visited receivers, because each has length at least $W-2$ and a template length at most $W$. The same holds for the tail of the last template. Hence at least $\lceil u/2\rceil$ receivers are visited, enough for $d$; there cannot be premature exhaustion of templates since their total length suffices. For $d=1,2$ put four non-endpoint demands first and apply this same rule (there are at least four non-endpoints). The second short template, if present, starts no later than the third receiver, so neither short template meets an endpoint.

For $d\ge3$ each endpoint meets at most two short templates, including any that started in an earlier receiver. Match the $2d$ endpoints in pairs to the short templates so neither endpoint takes any ordinary tests from that template. Indeed each template excludes at most two endpoints; any proper subset of templates has at least $2d-2$ neighbors, and all together have all neighbors. This is Hall's theorem with two copies of every template. For $d=1,2$ the choice was already clean.

A receiver meets at most
\[
 m_* = q+2+(R+3)/[s(s-1)]
\]
templates, where the denominator in the last term means $s(s-1)=W$. Indeed if $m\ge2$ meet it, interior templates total at least $(m-2)W-6$ and endpoints at least four more. Assign the $c$ templates bijectively to actual groups. A low group may not feed its own receiver or its bridge partner by ordinary crosses. A short template may not come from either bridge endpoint or any of their assigned highs. These rules exclude at most $2q+6$ sources per template and at most $2m_*+1$ templates per source. Since
\[
 c\ge(qJ+R+4)/2>2q+6+2m_*+1
\]
by $s\ge6$, $J\ge43$, Hall applies: a set of at most $c-2q-6$ templates has enough neighbors, and larger sets reach every source.

## 2. Actual arms

Use the notation $V=(A\otimes B)/\langle x_i\otimes y_i\rangle$, $H_i\subset V$ the image of the two tangent arms at $i$, with generic actual pairs, and $\mathcal W=V^*$ as in NEGATIVE_TRANSFER. The quotient is legitimate on every slice because the third-factor arms give those radial products. Each assigned high has one exceptional label of weight one toward its receiver at order $\epsilon$ and a repeated set of $s$ of weight zero. A relation in the summation kernel of the high gives its exceptional component after division by $\epsilon$, hence the image before projection has dimension $L+f(s)-E=H$; the cross relations inside the repeated set have zero image. Use any $s$ labels of unassigned highs, and all labels on lows.

Order these $s$ marks by $p=0,\ldots,s-1$. The star centred at $p$ gives both ordered crosses to each lower mark. A short template reserves $p=3$ for the common target vector $e_P+e_Q$ of its assigned endpoints. Its remaining weights $1,2,4,5,\ldots,s-1$ have all subset sums from zero through $(W-6)/2$: $1,2$ cover through three and adjoining four and then each subsequent integer leaves no gap. Full templates use all $1,\ldots,s-1$. Thus either kind realizes the two-way ordinary split, assigning unused end length to the final receiver and ignoring those extra columns. Add $\epsilon^2\eta^{s-p}$ times the chosen target vector to mark $p$. The crossed difference for $p>p'$ divided by $\epsilon^2\eta^{s-p}$ is the desired column plus a term vanishing at $\eta=0$; its lower orders cancel exactly. All divided first-order columns have their prescribed limits when $\epsilon=0$. This uses only genuine arms including for every common star.

## 3. The normalized local rank problem

Consider an unpaired receiver, or a pair of linked receivers $P,Q$. The dual covector at one low receiver $S$ is $F\in\mathcal W$ killing its $s$ marks in both factors. Each assigned high $T_j$ requires a unique lift $G_j\in\mathcal W$, with $G_j-d_hF$ killing the two arms at $h\in T_j$, where $d_h=1$ only at the exceptional mark. These equations force exactly the $2s$ exceptional-to-repeated directed crosses on $F$ by compatibility; ordinary transfers add only crosses inside repeated sets or in different groups. A receiver has $P$ ordinary tests if unpaired (ignore the possible rounding excess), and $P-3$ if paired.

For a paired receiver choose $\alpha$ in the first endpoint and $\beta$ in the second. Let $i$ be their reserved centre with leaves $k_1,k_2,k_3$. All four labels lie outside both endpoints, their assigned highs and their ordinary input groups; the partner low supplies no ordinary input. Specialize
\[
 x_i=x_\alpha+\tau z,\qquad y_i=y_\beta+\tau w.
\]
Divide **only the radial test on each $F$ at $i$** by $\tau$. The normalized limits are $F_P(z,y_\beta)=0$ and $F_Q(x_\alpha,w)=0$. The six coupled crosses at zero separate, giving $F_P(x_{k_h},y_\beta)=0$, $F_Q(x_\alpha,y_{k_h})=0$ for $h=1,2,3$. Each $G_j$ still has its unscaled radial test $G_j(x_\alpha,y_\beta)=0$. This point is necessary: resampling an exterior mark or normalizing the lift equation would not be justified. We prove each separated enlarged system zero on a dense open of these specialized data, so both hold simultaneously and the coupled minor persists at nonzero $\tau$. Different pairs need not be specialized at once.

## 4. Fixed labels and independent equations

Set $C=2sl+P$, $D_0=\kappa_s-C=l\delta$. Fix the target, its $l$ assigned highs, the other ordinary groups' used repeated marks (at most $m_*s$), and, when paired, $i$, the three leaves and the partner anchor. Write $N$ for the number of exterior marks left generic. The additional five include the special centre already specialized. Always
\[
 N\ge r-s-qt-m_*s-5\ge r-(2q+3)t-R/(s-1)-2.
\]
We check that, before exterior tests, $F$ has dimension $N+D_0$. Project away the $s$ marks in both factors. The fixed ordinary/assigned rectangles have sizes at most $t$ with total at most $qt+m_*s$. For the first endpoint the special group has first vectors $x_\beta,x_{k_1},x_{k_2},x_{k_3},z$ and second vectors $y_\beta,y_{k_1},y_{k_2},y_{k_3}$. Its radials, normalized radial and three tests are distinct cells; pad this to a generic $5$-square. The other endpoint uses its transpose with $\alpha,w$. The combined sizes sum to at most
\[
 B_0=q(2s+1)+2s+5+(R+3)/(s-1).
\]
Since $2t\le a+1$ by NEGATIVE_TRANSFER, all sizes are at most $a-s$. If $a\ge3s+2$, they are at most $(a-s)/2$ and $B_0\le2(b-s)$ using $2b\ge qJ+R+2$ and $q(J-2s-1)\ge s(s-1)$. Hence the sum of squares is at most $(a-s)(b-s)$, sufficient by NEGATIVE_TRANSFER. If $a\le3s+1$, $b-s\ge qJ+R+1-4s$ and $B_0<b-s+1$: indeed it suffices that
\[
 q(J-2s-1)+R(1-1/(s-1))>6s+3+3/(s-1).
\]
For $q\ge2$ use $2s(s-1)$; for $q=1$ use $R\ge J-W=2s+\delta\ge2s+1$ and $s(s-1)+(2s+1)\cdot4/5>6s+3+3/5$ for $s\ge6$. Thus the integer total is at most $b-s$ and the projected second vectors are jointly independent. Counting fixed radial tests, the $C$ extra entries, and the owner conditions now gives $N+D_0$ as stated.

For fixed $F$, the freedom of each $G_j$ before exterior tests is at most $N-\delta$. Indeed its homogeneous differences lie on the $(a-t)$ by $(b-t)$ quotient by its assigned high, with the remaining fixed radial tests. In the paired case the three tests at $\alpha,\beta,i$ are the two diagonals and one off-diagonal of two generic marks after this projection, hence independent since both dimensions are at least two. All other fixed marks are independently generic there, so their scalar tests have maximal rank up to capacity (one can extend independent products by further coordinate products). For a homogeneous difference prescribed on two highs, ignore the single radial at $i$ if paired. The freedom is zero if $2t\ge a$, otherwise at most $[N+E-f(2t)+1]_+$. These estimates are valid simultaneously on a common open of fixed marks.

We have $a\ge13$, $b\ge28$ (if $q=1$ use $R\ge2s+1$), $r>a(b+1)/3$, and
\[
 (2q+3)t+R/(s-1)\le(qJ+R)\max(5t/J,1/(s-1))\le70b/43.
\]
Thus $N>ab/3-70b/43-2\ge\max(4a-6,2b+2)$. In particular $N\ge D_0+2$, $N>\delta$ since $D_0\le\kappa_s<L$ and $\delta<J<L\le2b$. Also for $2t\le a$,
\[
 f(2t)-E=t(L-3t+1)+\delta\ge L+3
\]
by $t\ge7$, $L\ge t(t-1)+1$. The two-high freedom above is therefore at most $N-(D_0+2)$.

## 5. Exterior incidence, including the paired limit

Even ignoring the special centre, all remaining $r-1$ radial pairs are generic, so any nonzero $F$ has rank at least two ($r-1>a+b-2$). Killing any $t$ genuine nonspecial marks in both factors forces a form vanishing at the other nonspecial radials to be zero, since the leftover dimension is $[1-\delta]_+=0$. Thus the lifts are unique; no lift can be proportional to a nonzero $F$, because the weights zero and one force $F$ to kill at least one more mark besides its $s$ owners. This argument also rules out a nonzero tuple with $F=0$.

Here are the details of the exterior-label argument to make explicit which hypotheses are used. If $l=0$, the $N$ generic scalar tests suffice directly. Otherwise suppose the normalized system has a positive-dimensional vector kernel generically. Work on the projectivized kernel bundle over the dense constant-rank open of the pair data. It is irreducible; the $N$ exterior labels enter symmetrically, so every evaluation rank for a given sublist at a generic point is the same at every exterior label. Fix the exterior first factors. No nonzero rank-at-most-four quadratic vanishes on all of them, by $N\ge4a-6$ and the dimension of that symmetric matrix locus. If $F^t x,G_1^t x,\ldots,G_l^t x$ are independent at the exterior labels, the $N$ exterior second factors cost $(l+1)N$ conditions. By the counted dimensions the relative projective dimension is at most
\[
 N+D_0+l(N-\delta)-1-(l+1)N=-1.
\]
Otherwise take a minimal dependent set of $h$ lift evaluations modulo $F^t x$ on all exterior labels. $F^t x$ is not zero there by spanning and symmetry. The case $h=1$ implies global proportionality by the quadratic observation applied to the two-by-two minors and the rank of $F$, as in UNBOUNDED_DONORS. For $h\ge2$ the evaluation relation has projective coefficients $\alpha_0,\ldots,\alpha_h$ with $\alpha_j\ne0$ for $j\ge1$. If all ratios between lift coefficients are constant across labels, a fixed combination of the lifts is globally proportional to $F$ by the same observation. Count the last lift by $h$ coefficients in terms of $F$ and the previous $h-1$ lifts, leaving one of those prescribed on two groups. The $N$ second factors now cost $hN$. Ignoring unused lifts gives relative dimension at most
\[
 (N+D_0)+h+(h-2)(N-1)+N-(D_0+2)-1-hN=-1.
\]

Otherwise a ratio between two lift coefficients varies, and is pairwise distinct by symmetry on the irreducible bundle. For these lifts the two weighted evaluation spaces on exterior first factors of linear forms annihilating their respective $t$ marks, each of dimension $g=a-t$, meet in dimension at most one. Indeed two independent common words would give linear forms $L_1,L_2$ and $M_1,M_2$ with $L_1M_2-L_2M_1$ identically zero by the quadratic observation, hence a common scalar multiple, impossible at the at least two positions where $L_1\ne0$. Select $2g-1$ positions of full joint evaluation rank; on these each individual space has dimension $g$ by general position, with intersection one. Charge $h(2g-1)$ parameters for the projective coefficients at those positions. At fixed $F$ and other $h-2$ participating lifts, the two lifts then have at most $b-2t$ parameters left: their homogeneous weighted images lie in the respective weighted spaces tensored with the annihilators of their second-factor marks. The intersection has dimension $1\cdot(b-2t)$ and each map is injective. This is precisely the tensor intersection argument of VARIABLE_RATIOS. The $N$ exterior second factors still cost $hN$; the relative dimension is at most $-1-\Delta$ with
\[
 \begin{aligned}
 \Delta&=N-D_0+(h-2)\delta-h(2(a-t)-1)-(b-2t)\\
 &\ge r-2qa-a-2b+t-R/(s-1)-2\\
 &>ab(1/3-4/43-2/(3\cdot28))-12b/5+t-2>0.
 \end{aligned}
\]
Use $h\le q$, $D_0\le a+b-2t-\delta$, $q\le2b/43$, $R<2b$, $a\ge13$. All possible strata miss the generic data, proving the asserted zero kernel.

Thus every unpaired and every linked pair of receivers is full on a nonempty open. In the linked case this follows first at the normalized limit, then at nonzero $\tau$ by persistence of a minor, with unscaled lift radials throughout. The finitely many opens intersect on the actual common pair space. The columns of §2 at zero now fill the quotient; a full minor persists at nonzero perturbation parameters where all columns come from actual tangents. Lifting through the radial arms gives surjectivity. As in PEELED_TRANSFER, a nonzero $abc$-row full minor has total degree at most $2abc$ in the factor entries, so interpolation on $\{0,\ldots,2abc\}$ in each entry supplies integer factors as required. This proves the stated theorem, not H3 outside its hypotheses.
