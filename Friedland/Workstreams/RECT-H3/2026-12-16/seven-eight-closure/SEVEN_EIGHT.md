# Seven and eight rows: exact discrepancy, analytic widths and finite selection

**M.** For $a=7,8$ and $b\ge600$, the true critical tangent rank is $abc$ whenever $1\le t=c-(a+b-2)\le3b/4$. No congruence or slack restriction is imposed. Section 4 also gives an independent lower-gap interval for $7\le a\le24$. All conclusions include the official integer-grid witness.

**C (selection only).** At $78\le b<600$ the exact gates leave 36 triples in the long-third region outside the complementary upper results described in §5. This note does not infer any of the 36 ranks; those require separate genuine certificates.

Use §§1–3 of the companion **Exact mixed and repeated gates** (GATES), formulated there for arbitrary $a\ge5$, with all its pinned actual-row inputs. Keep $L=a+b-2,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R,\ \sigma=RL-cE$. The other archived inputs are G49B, NEAR_DIAGONAL and WIDE at the same pinned commit as GATES. In particular the two exact tests require rank opens on the common incidence family, not merely correct target totals.

## 1. A shorter cyclic discrepancy formula

Write $R=am+h,\ 0\le h<a,\ D=2m-b,\ y=t-2D$. Take balanced $u_i=\lfloor(i+1)h/a\rfloor-\lfloor ih/a\rfloor$, $M_i=m+u_i,\ s_i=u_i+u_{i+1},\ d_i=D+s_i$ and $n_i=d_i+1$. Use
$$
 K_g=b-M_g,\quad \ell_g=D+y+a-2-s_{g-1},\quad N_g=R-M_g-M_{g-1},
$$
$$
 \sigma_g=\lfloor(g+1)\sigma/a\rfloor-\lfloor g\sigma/a\rfloor,\qquad
 X_g=K_g\ell_g-N_g+\sigma_g .
$$
Let $C_i-C_{i-1}=M_id_i-X_{i+2}$. With $\omega_i=-\{(i+1)h/a\}$ and $F_i=\omega_i+2\omega_{i+1}+\omega_{i+2}$ we have, up to an additive constant,
$$
 C_i=mF_i+D\omega_i-(D+1)\omega_{i+1}
 +(y+a-3)\omega_{i+2}-u_{i+1}-u_{i+2}-u_{i+1}u_{i+2}+\{(i+3)\sigma/a\}. \tag{1}
$$
Indeed taking differences uses $\omega_i-\omega_{i-1}=u_i-h/a$; the three binary terms have difference $u_i s_i-u_{i+2}s_{i+1}$. The constant part of the increments is determined by sum zero.

For $h=1,\ldots,a-1$ the values of $a(\max F-\min F)$ are
$$
 (16,10,10,10,10,16)\quad(a=7),\qquad
 (20,8,12,0,12,8,20)\quad(a=8).
$$
These small identities follow by taking the ranges of the sums of the three consecutive least nonnegative residues of multiples of $h$, with weights $1,2,1$. Also $\operatorname{mean} F-\min F\le 2(1-\gcd(a,h)/a)\le1.75$ by the mean and range of a single residue. Thus, whenever $D,y$ are nonnegative, (1) gives
$$
 \max C-\min C\le2.5m+t+10,\qquad
 \operatorname{mean} C-\min C\le1.75m+t+10 . \tag{2}
$$
The sum of oscillations after $mF_i$ is at most $D+(D+1)+(y+a-3)+3+1=t+a+2$.

## 2. Mixed construction for $1\le t\le.43b$

Suppose $b\ge600$. We have
$$
 bt/(2L+t)-2<D<bt/(2L+t)+2/a . \tag{3}
$$
Take G49B if $h=0$ and the four-owner theorem when $R=\lceil a(2b+t)/4\rceil$ and $b\ge3t+8$. Otherwise
$$
 0<e=ay-4h=a(2b+t)-4R\le at(2a-4+t)/(2L+t).
$$
Indeed if $b<3t+8$ then $t>b/4$ and the right side exceeds 4, so the ceiling still gives $e>0$. Thus $y\ge1$, and
$$
 \ell_g-n_i\ge a-3+\lceil(4h+1)/a\rceil-2\lceil2h/a\rceil\ge a-4\ge3. \tag{4}
$$
Also $t<2.45(D+2)$ by (3). If $D\le5$ this gives $t\le17$. For $a=8$ then $0<e<4$, impossible since $4\mid e$. For $a=7$ we have $e\le2$. If $e=2$ then $y=2,h=3$ and $t\le12$, which gives $e<2$. So $e=1,y=3,h=5$. Here $t\ge11$ since $7\cdot9\cdot19<1219$. Thus $D\ge4$ always, and $D=4,5$ uses the improved $10m/7$ in place of $2.5m$ in the first bound of (2).

Take the GATES shift
$$
 y_i=C_i+\left\lfloor(D+\lfloor2h/a\rfloor+1/2)m/2-(\max C+\min C)/2\right\rfloor .
$$
Use $q_i=\lfloor y_i/d_i\rfloor,\ r_i=y_i-q_i d_i,\ e_i=\mathbf1_{r_i>0},\ p_i=M_i-q_i-e_i$. For either regular size $p=p_i,q_i$ the bound $|d_i-D-\lfloor2h/a\rfloor-1/2|\le1/2$ gives
$$
 |p-m/2|\le (1.5m+t/2+6)/D+1\le1.5m/D+4\quad(D\ge6).
$$
For $D=4,5$ replace $1.5m$ in the first expression by $(1/4+5/7)m$ and use $t\le13$. In particular
$$
 .235m\le p\le.765m;\qquad .436m\le p\le.564m\quad(D\ge30). \tag{5}
$$
These inequalities prove positivity of the proposed label divisions. By (3) and $m\ge300$,
$$
 D/m\le.302,\quad (D+2)/m\le.309,\quad K_g\ge.694m .
$$
Indeed $D<.43b/2.43+2/7$ and $D/m=2D/(b+D)$. Thus $3(D+2)\le m$ and $2(D+2)\le K_g$. If $D<30$, use $K_g\ge m-30,\ d_i\le31$. Together with (5) this proves
$$
 p\le K_g,\quad p-d_i\ge.125m .
$$
Write $r=t/b$. The bounds (3) give
$$
 rm+a-4+\frac{t(a-2)}{2L+t}-\frac{2+r}{a}
 \ \le\ \ell_g\ \le\ rm+1.2a+1 .                       \tag{6}
$$
This follows by substituting for $D$ in $\ell_g-rm=t-(1+r/2)D-rb/2+a-2-s_{g-1}$; the upper bound also holds up to $r=.75$ for $a=7,8$. Now $p\ge\ell_g$: for $D<30$ use $\ell_g\le1.45D+11\le54$; for $D\ge30,\ r\le.365$ use (5) and (6); if $r>.365$ then $D\ge89$ by (3), so $p\ge.469m$ while $\ell_g\le.466m$.

The private-column pooling bound of GATES §2.2 holds also after deleting either or both incoming mixed third slots. To see this it suffices that
$$ p-\lceil p n_i/(\ell_g-2)\rceil\ge3 . $$
If $\ell_g-n_i\ge5$ this follows from $p\ge\ell_g$; otherwise $y\le4$ and $t^2/(2L+t)< y+4/a\le4+4/7$ by (3). Thus $r<.13$ and $D/m\le.117$. Now $3\ell_g\le3D+21\le p$ for the close cluster: for $D\ge30$ use $3D+21\le.421m$; for $15\le D<30$ use $p\ge.386m$ and $3D+21\le108$; for $D<15$ use $3D+21\le63$. Apply (4).

Consequently the regular clusters have the expected rank after any middle projection and up to two independent slot deletions. The whole foreground fits: at least $(a-2)m-2(m+1)$ ordinary rows are outside it while $\sigma_g\le(2L+t)/a+1\le.71m$. The two genuine mixed groups therefore pass the whole-slot tests of GATES; their combined size is at most $2(D+2)$. For any $s\ge1$ unassigned regular groups their supplement size $v$ is at least $.125ms$. If $v<K_g$, the pooled regular bound in middle dimension $K_g-v$ suffices since
$$
 v\ell_g-2(D+2)\ \ge\ .765ms .
$$
For $D<30$ use $\ell_g\ge t/2+a-4\ge8.5$, hence $\ell_g\ge9$, and $2(D+2)\le62$. For $D\ge30$ use $\ell_g\ge33$. This verifies the GATES ordinary subset criterion and proves the mixed interval.

## 3. Repeated construction for $.43b\le t\le.75b$

Continue with $b\ge600,\ a=7,8$, taking G49B if $h=0$. By (3)
$$
 D\ge103,\quad m\ge351,\quad m/D\le3.41,\quad D/m\le.43,\quad
 t/D\le2.83 .
$$
Use $D>.43b/2.45-2$, $D<.75b/2.75+2/7$, and $t<(D+2)2.77$. Here $y\ge0$. In particular $K_g>n_i$ for all $g,i$.

Take
$$
 y_i=C_i-\min C+\lambda,\qquad 0\le\lambda<D,
$$
with the same division convention as before. For each donor let $Q_i$ be the maximum possible $q_i$ over these shifts. Then
$$
 Q_i\le (C_i-\min C)/D+1\le12.46,\qquad
 \sum_i(Q_i+1)\le a\left(\frac{1.75m+t+10}{D}+2\right)<88
$$
by (2). Since the shifts have distinct residues modulo $d_i$ for a fixed donor, we may avoid all residues $1,\ldots,Q_i+1$ at every donor. The zero residue needs no avoidance.

Thus $q_i\le12$, and when mixed $r_i\ge q_i+2$, which gives
$$
 p_i-d_i+r_i=K_{i+1}-q_i-1+r_i\ge K_{i+3}.
$$
Moreover $p_i\ge m-13\ge2d_i$ and $p_i\ge K_g+5$ for every $g$. These are the incidence hypotheses of GATES §3 including the unmixed case. At a fixed $g$ use $i=g-2,\ j=g-3,\ p=p_i,\ P=p_i+e_i,\ q=q_j,\ \ell_*=\ell_g-q-e_j$. By (6),
$$
 .43m+3.46\le\ell_g\le.75m+10.6,\qquad
 \ell_*\ge.43m-9.54,\quad 2P\le5\ell_*,\quad p-\ell_g\ge3q+1 .
$$
For the lower length use $t(a-2)/(2L+t)\ge.43\cdot5/2.45$ and $m\ge351$ for the ratio. Finally
$$
 \delta=N_g-p-q-e_i-e_j-\sigma_g
 \ge(a-3)m-.79m-18
 \ge\max\{(a-3)K_g,\ r_i+q(n_i-d_j)\}.
$$
Indeed $\sigma_g\le(2.75b+12)/a+1$, $D\ge m/3.41$, and $n_i-d_j\le2$. These are precisely the repeated-plane branch and full symmetric completion of GATES §3. This proves the analytic width assertion in the introduction.

## 4. Uniform small-axis addendum

**M.** More generally, if $7\le a\le24$ and $b\ge1000a$, then every $1\le t\le b/3$ satisfies H3. For $t\le27$ the four-owner criterion holds since $(at-1)(2a-4+t)<27\cdot71a<2b$. Otherwise take $h\ne0,e>0$ as in §2; the same proof of (4) holds. Use the balanced construction of WIDE. The estimates (3) give
$$
 m\ge500a,\quad D\ge12,\quad D/m\le.251,\quad
 \ell_g\ge t/2+a-4\ge17,\quad\ell_g\le rm+1.2a+1\le.337m .
$$
Indeed $28/(2.002+.004)-2>11$, and the upper estimate follows from (6), whose derivation also gives that bound for these $a$ at $r\le1/3$. The partial sums have range at most $2b+t+6a\le4.68m$ by MIX §1, so the same centering as §2 gives $|p-m/2|\le2.60m/D+2$. Hence $.28m\le p\le.72m$. When $D\ge25$ we have $p\ge.395m$; when $D<25$, $t<64$. In both cases
$$
 \ell_g\le p\le K_g,\quad p-d_i\ge.14m,\quad
 3(D+2)\le m,\quad 2(D+2)\le K_g .
$$
If $\ell_g-n_i\le4$ then $y\le4$, and $t^2/(2L+t)<4+4/7$ gives $r<.05$ since $b\ge7000$. Therefore $\ell_g\le.053m$ and $p\ge3\ell_g$. Otherwise $\ell_g-n_i\ge5$. In view of (4), both cases give the regular private pooling estimates through two slot deletions. The unassigned count is at least $(a-2)m-2(m+1)$ while $\sigma_g\le.68m$. For $s$ unassigned regular groups, $.14ms\ell_g-2(D+2)>.72ms$ verifies the supplement test. This proves the addendum by the same mixed construction.

## 5. Exact overlap and finite ledger

For $a=7,8$ the analytic upper inputs used in forming the complement are $E\le(4-\sqrt2)b$ for seven rows and $E\le3b$ for eight rows, at $b\ge78$. The first is the companion seven-row upper proof; the second is the archived eight-row upper theorem in five-rows-and-third-width. Since $E=\lfloor abL/(2L+t)\rfloor$, for $b\ge600$ and $t>.75b$ we have
$$
 E/b < \begin{cases}
 7\cdot605/(2\cdot605+450)<4-\sqrt2,&a=7,\\
 8\cdot606/(2\cdot606+450)<3,&a=8.
 \end{cases}
$$
Use that $L/b=1+(a-2)/b$ decreases with $b$. For the finite window $78\le b<600$, $t\ge b$ similarly gives upper bounds $7\cdot83/(2\cdot83+78)$ and $8\cdot84/(2\cdot84+78)$, respectively below the two thresholds. Thus it suffices there to enumerate $1\le t\le b$, stopping at the first covered value since $E$ decreases weakly. The seven-row stopping test uses $(4b-E)^2\ge2b^2$ with $E<4b$.

**C, integer selection only.** The separate JavaScript replay runs under Node without packages. Below the two upper cutoffs it uses the same G49B, four-owner, mixed and repeated tests as GATES. Balanced slack rotations and a charged fallback are only alternative searches for allowed integral slacks summing to $\sigma$. Each accepted witness is required to satisfy every gate at every owner. The optional charged fallback subtracts the available slack from positive increments in cyclic order: their sum is at least $\sigma$, since the sum over all unadjusted increments is $\sigma$. All arithmetic is within the exact integer range and floor/ceiling margins of the GATES replay. The initial numerical filters and caps on shifts can only omit attempts.

* $a=7$: 126,252 considered; 18,592 divisible, 3,539 four-owner, 60,787 mixed, 43,297 repeated, 1 charged repeated, **36 remaining**.
* $a=8$: 119,190 considered; 15,522 divisible, 5,061 four-owner, 60,690 mixed, 37,913 repeated, 4 charged repeated, **none remaining**.

The 36 are $(7,b,b+8)$ for even $78\le b\le130$, $(7,b,b+9)$ for odd $79\le b\le91$, and $(7,b,b+10)$ for $b=78,80$. The log uses $[b,t]$, not $[b,c]$. The literal ranks for this list, the smaller-width windows $b\le77$, and the upper regions are separate inputs to an integration proof. No success on the scalar selection loop is used instead of a missing rank argument. In the mathematical branches here the integer conclusion follows from GATES' actual full minor and grid interpolation.
