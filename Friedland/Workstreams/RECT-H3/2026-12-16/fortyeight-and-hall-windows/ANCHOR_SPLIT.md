# Anchor stripping and flexible groups as short as d+2

**M.** Use the split-ladder proof, especially the actual normalized rows of §2 and the unguarded receiver test of §4. A group below occupies disjoint labels of one donor and uses at most two distinct permitted receivers. Reserve all labels of a visiting group at a receiver, including ordinary products with no derivative assigned there, placing them in distinct slots within that group. The local weight is one plus the number of derivatives assigned to that receiver at the evaluation. For combinations the unguarded test applies if $M_{i+1}\ge K_g$, in particular for balanced counts. This note does not appeal to a scalar budget to certify slot feasibility.

## 1. Removing leading anchors

Let $d\ge1$, and in a group of $p$ labels designate $n$ anchors with $0\le n<d$. Write $D=d-n$. The other $p-n\ge D+1$ labels will form a residual packet of class $D$. The anchors give independently assignable tokens
$$
          p+d+1-2j,\qquad 1\le j\le n,
$$
and the residual packet contributes its own list, with a kernel now of dimension $D$.

Here are the precise evaluation rows and joint limit. Use the split-ladder within-packet formula with another small parameter $\epsilon$. Give the residual labels their own slopes $\tilde u_v\ne0$ and velocity vectors $\tilde V_v$, using
$$
 (u_v,V_v)=(\tilde u_v,\epsilon^{n+1}\tilde V_v).
$$
For anchor $j$ use $(u_j,V_j)=(\epsilon^{n+1-j},\epsilon^j E_{\alpha_j})$, with $\alpha_j$ any permitted receiver. Send $\epsilon$ to zero before the residual limits, initially keeping the residual slopes nonzero and distinct. All anchor and residual choices are within a single packet center.

At a residual evaluation $v$, the anchor terms have leading vector factors $-\epsilon^j E_{\alpha_j}/\tilde u_v$. The internal terms have a common factor $\epsilon^{n+1}$. Use kernel basis rows with unit projections onto the anchors to recover each anchor column separately by scaling. The kernel vectors vanishing on all anchors have dimension $D$ and restrict invertibly to any $D$ residual positions: combine those positions and the anchors in the original $d$-coordinate test. Thus the internal rows on division by $\epsilon^{n+1}$ are exactly the class-$D$ system.

At anchor evaluation $h$, terms from other anchors $j$ have leading factors $-\epsilon^{j+h-n-1} E_{\alpha_{\min(j,h)}}$, with exponent strictly less than $h$. Use basis vectors with unit projections onto the other anchors and scale to separate these columns. For the remaining $D+1$ basis vectors, vanish on the other anchors. Dividing by $\epsilon^h$ gives the combinations
$$
      -\sum_{v\ {\rm residual}}\frac{w_v}{\tilde u_v}P_g y_{iv}
                 \quad\text{at }g=\alpha_h
$$
with the common projected third evaluation of $h$. Their coefficient vectors are independent: restriction to any $D+1$ residual coordinates is invertible on the kernel vanishing on the $n-1$ other anchors. To maintain this in the subsequent residual limits, for a core-plus-tail packet choose unit restrictions on the first $D+1$ core positions. Multiply each combination by its own core slope. Ratios to every unselected slope tend to zero by the ordered core and tail scales of §2, giving pure core columns. For the special two-pair packet below all limiting residual slopes are finite and nonzero, so the weighted combinations retain full coefficient rank with no further scaling.

Consequently anchor $j$ sends $p-j$ derivatives from later evaluations, and $n-j+D+1=d+1-j$ from its own evaluation. The residual and anchor rows use disjoint basis directions at each evaluation. Whether separated or still combinations, the coefficient vectors visiting any fixed receiver at a given evaluation are independent together with its ordinary coordinate: the residual combinations involve no anchor labels, and the anchor-only products have distinct indices. At residual evaluations use the same property of the residual packet. Thus the reverse cyclic receiver proof applies verbatim, using the full group as reserved support. There are no extra ordinary products at repeated assignments.

## 2. Every two-recipient split on d+2 through 2d+2 labels

**Claim.** For $d+2\le p\le2d+2$, and any $0\le x\le dp$, a choice of genuine rows delivers $x$ derivatives to one permitted receiver and $dp-x$ to another. This is a choice of packet structure as well as of recipients.

First let $p=d+1+r$ with $1\le r\le d$. Remove $d-r$ anchors, leaving class $r$ with $2r+1$ labels. A core of $r+1$ and $r$ tails gives all tokens $1,\ldots,2r$. The anchors supply in ascending order
$$
           3r+2,\ 3r+4,\ \ldots,\ 2d+r
$$
if any. For $r\ge2$, the first list has all subset sums through $r(2r+1)$, and $3r+2\le r(2r+1)+1$. Every next entry increases by two, so appending each preserves the full interval of subset sums.

For $r=1$ the tokens are $1,2,5,7,\ldots,2d+1$, stopping after $1,2$ if $d=1$. Their sum is $T=d(d+2)$. All subset sums except possibly $4,T-4$ occur. For $d=1$ this is immediate, and for $d=2,3,4$ the lower-half sets from direct addition are respectively $\{0,1,2,3\}$, $[0,3]\cup[5,7]$, $[0,3]\cup[5,12]$. Thereafter, for current $d\ge4$ the next entry $2d+3$ is at most $T-9$, so $[5,T-5]$ and its translate are consecutive or overlapping. This proves the subset-sum assertion by symmetry.

For a requested side of size four when $d\ge2$, remove only $d-2$ anchors, all assigned to the other side. The residual class two has four labels. Pair them and use slopes tending to centers $1,2$ with internal differences $\tau^2$. Use velocities with centers $0,E_B$ and internal differences $\tau E_A$, where $A$ is the side requesting four, $B$ the other. At each evaluation the paired column dominates with factor $\tau^{-1}E_A$, so scaling one kernel row gives that column at $A$. The remaining kernel line vanishes on the mate and gives a nonzero combination of the opposite pair at $B$: its opposite-pair restriction is nonzero by the two-coordinate test, and both cross divided differences tend to $E_B$. These four evaluations deliver four derivatives to each side before counting the anchors, as required.

Finally $p=2d+2$ is the enlarged group with $r=1$ in [EARLIER_MARGINS](EARLIER_MARGINS.md) §1: core $d+2$ and $d$ tails give all splits except possibly $2,dp-2$. For these take two disjoint pure cores of size $d+1$ and put one size-two token alone on the small side. One may still place all $p$ reserved labels in distinct slots as for a single group. This completes the claim.

## 3. Sharper arbitrary-margin theorem

For a donor of class $d\ge1$ using $h\ge2$ permitted receivers, prescribe nonnegative integer margins summing to $dM$. It suffices for the availability of the corresponding genuine derivative rows that
$$
                   M\ge(h-1)(d+2).
$$
Define
$$
       n=\left\lfloor\frac{M-h+1}{d+1}\right\rfloor,\qquad
       p_*=\lceil M/n\rceil .
$$
There are $n\ge h-1$ groups, of lengths $\lfloor M/n\rfloor,\lceil M/n\rceil$ summing to $M$, with the longest $h-1$ groups having lengths between $d+2$ and $2d+2$. Indeed
$$
              n(d+1)+h-1\le M\le n(d+1)+h-1+d .
$$
All lengths are at least $d+1$. Treat the longest $h-1$ as flexible and all others as unsplit. Each unsplit group gives its entire length times $d$ to one receiver by the ordinary plain ladder. Assign these groups first: for current delivery $c'$ the outstanding total is at least $hc'$, so one margin can absorb it.

When $h$ margins and $h-1$ flexible groups remain, every group delivery is between $C=d(d+2)$ and $d(2d+2)<2C$. The case $h=2$ follows from §2. Otherwise take the smallest margin $x$. If $x$ is at most the smallest group delivery $v$, the other margins sum to at least $(h-1)v-x$, so at least one can absorb $v-x$. If $x$ is larger than the smallest group delivery, take the largest group delivery $v$. Necessarily $x<v$ by averaging, and $v-x<C<x$ fits on any other margin. Split the chosen group by §2 and delete the margin $x$. Induction completes the assignment. The argument even permits zero margins.

Every group uses at most two receivers. The elementary receiver test from [EARLIER_MARGINS](EARLIER_MARGINS.md) §3 still applies: reserve the whole of each visiting group (at most $p_*$ labels per group). A donor delivering $x_g$ to $g$ contributes at most
$$
               \min(M,\lfloor x_g/d\rfloor+(h-1)p_*)
$$
such labels there, since unsplit contributions are paid for by their deliveries. Actual loads at each evaluation are at most $d+1$. Given group lengths at most $e_g$, the slot condition
$$
  D_g=X_g+\delta_g,\quad\delta_g\ge0,\qquad
  N_g-P_g^{\rm res}-\delta_g\ge(e_g-1)d_*
$$
is sufficient by decreasing-weight placement on increasing current loads, with $d_*$ the largest visiting class and $P_g^{\rm res}$ the total number of reserved labels there. This uses the unguarded receiver hypothesis of the split-ladder proof for all combinations. A direct valid slot placement suffices instead of the displayed inequality. No conclusion of global feasibility is made from the sender threshold by itself.

## 4. Automatic packet lengths for balanced counts

In strict long-third H3 let $a\le b,\ L=a+b-2,\ c>L,\ E=ab-R$ and use balanced counts ($|M_i-M_j|\le1$). For every sender in §3 with $a\ge4h+12$, its $p_*$ is at most **every** $e_g$. Thus the size gate on the groups, and the successor requirement for the unguarded proof, are both automatic in this setting; the slot-load test remains.

Put $\mu=R/a,\ \kappa=E/a,\ \rho=R/E,\ D=\mu-\kappa$. Here $\rho\ge1$, $b=(1+\rho)\kappa$, $M_i\le\mu+1$, $K_i\ge\kappa-1$ and $d_i\le D+2$. Since $E\ge L$ and $\sigma=RL-cE<L+c$, one has $\sigma/E<(1+\rho)L/(E+1)<1+\rho$. Hence
$$
 e_g\ge c-2\mu-2>\rho D+(a-3)\rho-3
$$
by $c=\rho L-\sigma/E$ and $\rho b-2\mu=\rho D$. If $\rho\ge2$, then $\rho D=(\rho-1)\mu\ge\mu$, so $e_g>M_i$.

Suppose $1\le\rho\le2$. Then $\kappa\ge a/3\ge(4h+12)/3$. For the sender $i$, the floor defining $n$ and $M_i=d_i+K_{i+1}$ give
$$
 n>\frac{K_{i+1}-h}{d_i+1},\qquad
 \frac{M_i}{n}<\frac{(\mu+1)(D+3)}{\kappa-h-1}
 \le \rho D+3\rho+\rho(h+2)\frac{\kappa+3}{\kappa-h-1}.
$$
The last ratio is at most $4-15/(h+9)$, since it decreases with $\kappa$. Finally
$$
 a-6-3/\rho-(h+2)(4-15/(h+9))
 \ \ge\ -5+15(h+2)/(h+9)>0\qquad(h\ge2).
$$
Therefore $M_i/n<e_g$, proving $\lceil M_i/n\rceil\le e_g$ with all roundings retained.

The Split ladders §§1–4 used above are frozen in `1660eff1a996e3ec08a68beabc19a621409667b0`, twelve-sixtyfive-and-seam-atlas/SPLIT_LADDER.md. SECOND_GAP §1 is at `6ca201c9358e479bda99f089e3dc1501e9db60e8`.
