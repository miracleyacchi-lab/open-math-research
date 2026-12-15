# Linear-width interior extension, nine through twenty-four owners

**M+C.** Assume strict H3, $9\le a\le24,\ b\ge600,\ 1\le t=c-(a+b-2)\le3b/4$. Then the actual tangent sum at the critical rank has full dimension $abc$ and the official integer witness exists. No parity or slack condition occurs. The C part consists solely of checking bounded scalar profiles in §2, not rank sampling and not an inference about large widths from a finite sweep. Sections 3–4 are analytic. The main new steps are an endpoint Hall allocation and a symmetric completion even when an incoming core does not project onto the full receiving space.

Use the exact tests and genuine geometry of **Exact mixed and repeated gates** (GATES §§1–3), and §1 of **Seven and eight rows** (SEVEN), with their pinned inputs. The cyclic identity there is valid at arbitrary owner counts; the binary antiderivative in (1) of SEVEN is $-u_{i+1}-u_{i+2}-u_{i+1}u_{i+2}$. Also use SECTOR §§1–3 and the normalized CUBEROOT theorem as pinned there. All arithmetic below is for the strict long-third case only.

## 1. Common margins

Use $L=a+b-2,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R,\ \sigma=RL-cE$. Write $R=am+h,\ 0\le h<a,\ D=2m-b,\ y=t-2D,\ r=t/b$. Initially take $u_i=\lfloor(i+1)h/a\rfloor-\lfloor ih/a\rfloor$ and use $M_i=m+u_i,\ K_i=b-M_i,\ s_i=u_i+u_{i+1},\ d_i=D+s_i,\ n_i=d_i+1,\ \ell_g=D+y+a-2-s_{g-1}$. The notation $N_g,\sigma_g,X_g,C_i$ is that of SEVEN §1, with balanced slacks. Take G49B for $h=0$ and the four-owner theorem for its rounding identity when $b\ge3t+8$. Otherwise
$$
 0<e=ay-4h\le at(2a-4+t)/(2L+t).
$$
Indeed for $b<3t+8$ we have $t>b/4$ and the upper expression exceeds 4, forcing $e>0$ even after the ceiling. In particular $t\ge3$: for $t=1$ that upper bound is less than one, for $t=2$ less than two with $e$ even. Then $D\ge0$ by the critical lower bound below. As in SEVEN,
$$
 \frac{bt}{2L+t}-2<D<\frac{bt}{2L+t}+\frac2a,\quad
 \ell_g-n_i\ge a-4\ge5,\quad
 rm+a-4+\frac{t(a-2)}{2L+t}-\frac{2+r}{a}\le\ell_g\le rm+a+r+\frac{t(a-2)}{2L+t} .
 \tag{1}
$$
This gives $\ell_g\le rm+1.2a+1$ for $r\le.43$ and $\ell_g\le rm+1.28a+1$ for $r\le.75$.

With $\omega_i=-\{(i+1)h/a\}$, $F_i=\omega_i+2\omega_{i+1}+\omega_{i+2}$, SEVEN (1) gives
$$
 \operatorname{osc}(C-mF)\le t+a+2,\qquad
 \operatorname{osc}(C)\le4(1-1/a)m+t+a+2.                 \tag{2}
$$

## 2. Small cyclic counts $D\le7$

Then $t<(D+2)(2+(2a-4+t)/b)\le9(2+(44+t)/600)$ gives $t\le18$. Hence $e/a\le18\cdot62/1262<1$ and $1\le y\le4$. Use $M=300\le m$. The companion integer code enumerates the following **superset of profiles**, not any range of actual $b$:
$$
 9\le a\le24,\quad 0\le D\le7,\quad 1\le y\le4,\quad 1\le h<a,\quad
 t=2D+y\ge3,\quad e=ay-4h>0,\quad e(1200+2a-4+t)\le at(2a-4+t).
$$
It gives 576 profiles. No input from floating-point estimates is needed.

### 2.1. Common-shift profiles

Let $P_0=D+a+2$. The first 555 successful tests (not necessarily consecutive in the loop) verify $d_i\ge2$ for all $i$ and
$$ M(d_i-F_i+F_j)\ge t+a+2+(d_i+d_j)P_0 \qquad\text{for all }i,j. \tag{3} $$
The code uses $aF_i$ in integers. The coefficient on the left is positive, so the same is true with $m$ in place of $M$. By (2), $C_i-C_j\le d_i m-(d_i+d_j)P_0$. Thus the integer intervals $[d_i P_0-C_i,d_i(m-P_0)-C_i]$ have a common integer $\lambda$; take $y_i=C_i+\lambda$. GATES' two regular group sizes are both at least $P_0$ by integer division (the primary size is $M_i-\lceil y_i/d_i\rceil$). Thus $p\ge P_0\ge\ell_g$ and $p\le m+1-P_0\le K_g$ for every group. All triple and incidence bounds hold since $D+2\le9,\ m\ge300$. By (1) the private pooling test holds through two slot deletions. The foreground fits because at least $(a-2)m-2(m+1)$ ordinary rows are outside, while $\sigma_g\le(2L+t)/a+1\le.56m$. Every unassigned regular group has at least $a$ supplements. For $s$ such groups of total size $w$ with $v$ supplements, $w\le v+s(D+2)$, and $(\ell_g-1)v\ge3s(D+2)$ since $\ell_g\ge8$. Thus $v\ell_g-2(D+2)\ge w$, verifying the ordinary test of GATES §2.3 by its pooled regular rank in dimension $K_g-v$ when $v<K_g$.

### 2.2. The other 21 profiles: all allowed edges

For the 21 explicitly listed exceptions to (3), the code checks $a\ge15,\ D\le2$. Replace the word, preserving its sum $h$: isolate ones if $y=1$, use $\lfloor4a/25\rfloor$ nonempty runs each of ones and zeros if $y=2$, isolate zeros if $y=3$, and for $y=4$ repeat $(0,2,1)$ as many times as possible, append ones and change the first $a-h$ twos to ones. The deterministic words are in the replay. Recompute $M_i,K_i,s_i,d_i,\ell_g,N_g,X_g$ from that word. The code checks that the sizes form two or three consecutive positive integers from $d_-$ to $d_+\le5$, $d_-\le3$ and each class has at least three donors. Also $\ell_g\le28,\ \ell_g-d_+-1\ge3$.

Let $H=\sum_i d_i=aD+2h$, $T=\sum X_g=\sum M_i d_i$. For a fixed size $d$ with $n$ donors write $N$ for the number of its labels. Then
$$ mH\le T\le(m+2)H,\quad mn\le N\le(m+2)n . $$
For a target $g$ abbreviate $s=s_{g-1},\ B=D+y-s,\ C=(D+u_g)\ell_g+h-s\ge0$. We have exactly
$$
 X_g=mB-C+\sigma_g,\qquad \sigma_g\le(4m+2a-4+t-2D)/a+1 .
$$
The code checks $1\le B\le d_-+2$. Round the ideals $NX_g/T$ into integer counts $q_{dg}$ preserving all class and weighted target sums, with error at most 6. Indeed round the largest size row if three sizes occur, preserving its sum. Round the $d_-+1$ row down to the required congruence class modulo $d_-$ at every target, then add $d_-$ at distinct targets to restore its sum. The shortfall is a multiple of $d_-$ strictly smaller than $ad_-$ by the total identity. Solve the $d_-$ row exactly. The error is at most $d_-+1+(d_-+2)/d_-\le6$.

For all $m\ge M$, the resulting bounds on $M q_{dg}/m$ are
$$
 A=\frac{nM(MB-C)}{H(M+2)}-6,\qquad
 Z=\frac{n(M+2)}{HM}\left(M(B+4/a)+s+1+(2a-4+t-2D)/a\right)+6 .
$$
Indeed divide the ideal bounds by $m$ and substitute the largest reciprocal $1/M$ in the unfavorable terms, dropping negative terms in the upper bound. Preassign $p=d+1$ labels at **every** allowed edge (all but a donor's own and full targets). In each class the replay checks
$$
 M\ge(a-2)p,\quad A\ge np,\quad
 n(M-(a-2)p)-2Z\ge M+2,\quad n(M-(a-2)p)-Z\ge2(M+2).
$$
Consequently the residual row and column counts are nonnegative. Multiplying the last two inequalities by $m/M$ verifies Hall for one or two donors since they miss at most two targets or one target, respectively. Every set of at least three sees all targets. Integral residual allocation follows by cloning the labels.

These small groups still give actual ranks. At $g$ a group with $p'\ge\ell_g$ labels uses CUBEROOT and private pooling since $\ell_g-d-1\ge3$. For a shorter group use $d+1$ private middle directions; linear velocity and generic columns give $p'(d+1)$ tests there by independent third vectors and $p'\ge d+1$. Their total reserved directions are at most $6(a-2)< K_g$. The dimensions wasted by reserving these directions instead of pooling them are at most $6(a-2)\ell_g\le.56(a-2)m$. The total assigned label count at the target is at most $X_g/d_-\le3.4m$ by the displayed formula ($a\ge15,\ m\ge300,\ B\le d_-+2$). Thus at least $(a-2)m-3.4m$ ordinary-only rows remain, more than the possible waste. If the large groups saturate the complementary coordinates these ordinary rows therefore fill the deficiency. Otherwise the small and large groups retain their full indicated numbers and the exact target budget suffices. This is SECTOR's genuine simultaneous path-and-pooling construction, with each assigned coefficient plane supported in the selected group for the local witness; unassigned ordinary projected columns and third vectors remain free in that witness. No artificial rank-one rows are counted.

## 3. Middle mixed interval: $D\ge8,\ t\le.43b$

Use the centered division of SEVEN §2, with the balanced word and GATES' zero-mixed convention. By (2), for either regular count $p$ at a donor,
$$
 |p-m/2|\le \frac{(13/6)m+(t+a+4)/2}{D}+1,\qquad
 t<2.51(D+2).
$$
As before $D/m\le.302$, $d_i/m\le.309$, $K_g\ge.694m$ and the triple intersection bounds of GATES hold. The first inequality gives
$$
 .214m\le p\le.786m,
 \qquad
 p/m\ge .34,\ .415,\ .455 \quad\text{for }D\ge15,\ 30,\ 60
 \text{ respectively}.
$$
Use $(t+a+4)/(2D)+1\le2.255+16.51/D$ and $m\ge300$. Consequently $p\le K_g$; for $D<30$ use $K_g\ge m-30$ and otherwise the two-sided bound. Also $p-d_i\ge.105m$: for $D<30$ we have $d_i\le31$, and for $D\ge30$ use $.415-.309$. The intended foreground fits because at least $(a-2)m-2(m+1)$ ordinary rows are not used by it and $\sigma_g\le.56m$.

If $r<.35$, then $p\ge\ell_g$ for all groups. Indeed for $D\le59$ use $\ell_g\le1.51D+27.1$ separately on $8\ldots14$, $15\ldots29$ and $30\ldots59$; for $D\ge60$ use $\ell_g\le.35m+1.2a+1$. In fact whenever both active regular groups at a target have sizes at least $\ell_g$, pooling at all three lengths is valid by (1), and the associated supplement test follows from
$$
 .105ms\ell_g-2(D+2)\ge .786ms\qquad(s\ge1)
$$
using $\ell_g\ge d_i+6\ge14$ and $2(D+2)\le.618m$.

It remains to consider a receiver where one active regular size is below $\ell=\ell_g$. Then $.35\le r\le.43$, so $D\ge85,\ m\ge342,\ D/m\ge.245$ by (1) (use $D>.35b/(2+44/600+.35)-2$). Thus $n_i/m\le.311,\ .467m\le p\le.533m$, $K=K_g\ge.695m$ and $\ell>.467m$. At each third length $l=\ell,\ell-1,\ell-2$ either both regular counts are at least $l$, giving the pooled bound, or a short group uses $n_i$ private coordinates and the other uses $\max(n_j,\lceil p_j^* n_j/l\rceil)$, where $p_j^*$ denotes its actual regular count here. In the latter case $l>.467m$ since some group is shorter than $l$. By GATES §2.2 and (1), these witnesses preserve all regular rows and need at most
$$
 .311m(1+.533/.467)+1<.670m\le K-6
$$
private middle directions. At $l=\ell$ one group is definitely short, so even after projecting away **six** generic middle directions the full regular row count $T$ remains. The length deletions just proved verify the whole-slot inequalities at $K$, using the pooled bound if both groups have become long.

For any nonempty subset of $s$ ordinary-only regular groups the free directions number at least $(.467-.309)ms=.158ms$. If $s\ge5$ these span the middle space as $K\le.755m$. If $s\le4$, use just six of those directions. The increment beyond the foreground is at least
$$
 6\ell-2(D+2)\ge(6\cdot.467-.618)m>4\cdot.533m ,
$$
since the regular part retains rank $T$ after that projection. This verifies the ordinary subset argument directly, without assuming all groups long or counting hypothetical derivatives. GATES §2 now gives simultaneous genuine rank.

## 4. Repeated interval: $.43b\le t\le.75b$

Use (1) to get
$$
 D\ge102,\quad m\ge351,\quad m/D\le3.47,\quad D/m\le.43,\quad t/D\le2.89 .
$$
Indeed $D>.43b/(2+44/600+.43)-2$, $D<.75b/2.75+2/9$, $t<(2+44/600+.75)(D+2)$. Thus $K_g>n_i$ for all $i,g$. Take $y_i=C_i-\min C$ **without residue avoidance**. By (2),
$$
 q_i\le4(1-1/a)\,3.47+2.89+26/102,
$$
so $q_i\le16$ and $q_i\le15$ at $a=9$. Consequently $p_i\ge m-17\ge\max(2d_i,K_g+5)$.

Use the repeated-plane branch of GATES §3, with one specific relaxation justified below. At $g$ use $i=g-2,j=g-3,\ p=p_i,\ P=p+e_i,\ q=q_j,\ \ell=\ell_g,\ \ell_*=\ell-q-e_j$. We have
$$
 \ell\ge.43m+5.89 \text{ at }a=9,\qquad
 \ell\ge.43m+7.09 \text{ at }a\ge10 .
$$
For this use (1), $t(a-2)/(2L+t)\ge.43(a-2)/(2+44/600+.43)$. Thus $\ell_*\ge.4(m+1)$, checking the $a=9$ edge by $.03\cdot351+5.89-16>.4$. If $r\le.70$ then
$p-\ell\ge.30m-17-1.28a-1\ge49$. If $r>.70$, then $D>.70b/(2+44/600+.70)-2$, hence $m/D<2.51$. Substituting $2.51$ in the preceding estimate for $q_i$ gives $q_i\le12$, and $p-\ell\ge.25m-13-1.28a-1\ge37$. Both give $p-\ell\ge3q+1$. Finally
$$
 \delta=N_g-p-q-e_i-e_j-\sigma_g
 \ge(a-3)m-.612m-25
 \ge\max\{(a-3)K_g,\ r_i+q(n_i-d_j)\}.
$$
Use $\sigma_g\le(2.75b+44)/a+1$, $n_i-d_j\le2$, and $D\ge m/3.47$.

**Why a deficient incoming core suffices.** We do not require $p_j-d_j+r_j\ge K_g$ when $e_j=1$. Retain the actual projections, incidence and exceptional labels of GATES §3.1. Because $p_j\ge2d_j$, the whole and mixed derivative domains $D_0W,D_*W$ are generally disjoint, by the pair specialization in REP §3. Their images modulo $D_*W'$ still have the needed dimensions $d_j,r_j$ and are independent as domains. A general projected map annihilating $D_*W'$ gives a jointly general pair of images, free of the primary data, even if its restriction to the entire core is not onto. It is the **full** map on core plus exceptional coordinates which must be onto for the isomorphism lift; that holds since $M_j-(d_j-r_j)=K_{j+1}+r_j\ge K_g$ when mixed. The exceptional columns are free on the basis extension open. For $e_j=0$ the incidence at $D_*$ is omitted and the core already spans.

At this target let $B$ be the projected span of all core columns of $j$. When mixed it has dimension $u=\min(K_g,p_j-d_j+r_j)$, and
$$ K_g-u\le q_j+1\le17 . $$
This follows from $p_j-d_j=K_{j+1}-q_j-1,\ r_j\ge1$. The projected map chosen in the preceding paragraph realizes this span independently of the primary regular tests by the same lift over the primary owner as in REP §4. Modulo $B$ the primary core tests alone span the full remaining product: its middle dimension is at most 17, less than $n_i$, and $p_i\ge\ell$. This is the elementary per-label linear-velocity case of CUBEROOT. Thus the foreground plus $B$ tensored with the third space is the entire ambient space.

A permutation of that core with its slopes and coefficient coordinates still preserves the foreground. On the common generic open, every $K_g$-subset of the list spans $B$: one such subset does since $p_j\ge K_g$ and $\dim B\le K_g$, and generic ranks are equal by permutation. Therefore the foreground increment function still has $f(K_g)=\delta$. All other regular background lists span as in GATES §3.3. Its symmetric submodularity proof applies verbatim, since the only place where full span was used was this endpoint. This verifies the repeated branch without the removed projected-core gate. No independence of different target witnesses is needed beyond their established nonempty opens on the common family.

## 5. Conclusion and replay

Sections 2–4 give the full stated interval. The genuine mixed or repeated limits, or the SECTOR row proof, lift by minors; ordinary grid interpolation of the nonzero integer minor yields the official witness. The JavaScript replay needs only Node and reports 576 possible profiles, 555 common-shift checks and the explicit list of 21 Hall profiles. It uses integer cross-products far below $2^{53}$, with only positive integer quotient floors whose numerators are small. It checks no tangent ranks and makes no extrapolation from one value of $b$: the inequalities at $M=300$ and (3) have already been proved sufficient for **all** $m\ge M$. No smaller-width or longer-axis conclusion is asserted in this note.
