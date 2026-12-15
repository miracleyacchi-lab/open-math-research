# Six rows: closing the one-unit seam $E=2b+1$

**M.** For strict long-third rectangular H3 with $a=6$, $L=b+4<c<5(b-1)$, $R=\lceil6bc/(L+c)\rceil$ and $E=6b-R=2b+1$, the genuine critical tangent rank is $6bc$ and the prescribed bounded integer-grid witness exists if $b\ge27$. This proof uses no finite rank experiments.

Use the initial genuine radial limit and ordinary rows of G67-V/S §2 (2026-12-16/affine-fiber-and-split-global-ranks/SPLIT_GLOBAL.md), common-row normalization G49A (2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §1), and the original unaugmented normalized cubic-root theorem (2026-12-16/interior-switches-and-wide-diagonal). Only one donor's derivative rank needs to be prescribed at each receiver. In particular no common first row of the full maps is imposed at two distinct sources in one test.

## 1. Two full receivers and alternating packets

Since $E=\lfloor6bL/(L+c)\rfloor$, for $x=2L-c$ we have
$$
                 1\le\frac{2bx}{3L-x}<2 .
$$
Equivalently $3L/(2b+1)\le x<3L/(b+1)$, so $x=2,3$ at these widths. Thus $c=2b+5$ or $2b+6$, and $U=c-2b+1\in\{6,7\}$.

Use indices modulo six. At even indices choose $K_0,K_2,K_4$ as balanced integers summing to $b-1$, in any order. For each even $i$ set $K_{i+3}=K_i+1$. Put $M_i=b-K_i$. The $K$ sum is $2b+1$, the $M$ sum is $R$, and $M_i\ge K_g$ for all pairs. At $i$ use the two full targets $i+1,i+2$. The residual derivative count per label is
$$
 d_i=M_i-1-(K_{i+1}-1)-(K_{i+2}-1)
    = b+1-(K_i+K_{i+1}+K_{i+2})
    =\begin{cases}1&i\text{ even},\\0&i\text{ odd}.\end{cases}
$$
Indeed the sum in parentheses is $b$ for even starts and $b+1$ for odd starts. At each target $g$, its own labels and two full incoming groups remove $2b-1+d_{g-2}$ third slots. The remaining third length and number of exterior ordinary labels are
$$
              \ell_g=U-d_{g-2},\qquad N_g=2b-d_{g-2}.
$$

Write $b=3k+s$, $s=0,1,2$, $k\ge9$. Each even $i$ assigns $p_B$ of its labels to $B=i+4$ (even) and $p_A=M_i-p_B$ to $A=i+3$ (odd). Use
$$
 p_B=\begin{cases}
 2 & s=0,\ K_B=k,\\
 3 & s=2,\ K_B=k+1,\\
 0 & \text{otherwise}.
 \end{cases}
$$
Thus **at most one** source sends residual derivatives to any target. We check the exact slot budgets $N_g+p\ge K_g\ell_g$ with $p$ its assigned count.

* Even $B$ needs at most $6K_B-2b+1$ extra rows. For $s=0$ the even $K$ are $k-1,k,k$, so the need is at most one at a $k$, nonpositive otherwise. For $s=1$ they are all $k$ and the need is nonpositive. For $s=2$ they are $k,k,k+1$, so only a $k+1$ can have positive need, at most three.
* Odd $A$ needs at most $7(K_i+1)-2b$. For $s=0$ this is at most $k+7$, covered by $p_A\ge2k-2$. For $s=1$ this is $k+5$, covered by $p_A=2k+1$. For $s=2$ and $K_i=k$ this is $k+3$, covered by $p_A\ge2k-1$. Finally for $s=2$ and $K_i=k+1$, the unique high even index is $i$, not $B$, so $p_B=0$ and $p_A=2k+1\ge k+10$ as required.

## 2. Why these simultaneous receiver ranks are genuine

Take generic quotient maps $P_v:\mathbf C^b\to V_v$, $\dim V_v=K_v$, and ordered bases $\Psi_i$ of $U_i=\ker P_i$. Use the radial limit of G67-V/S. At a source, abbreviate its middle columns as $y_j$. In the genuine differences at evaluation $j$ use the same distinct full slopes $t_h$ at both full targets and velocities $\theta v_{h,g}$ at its partial targets. Dividing the difference indexed by $h\ne j$ by $t_h-t_j$ gives full components $P_{i+1}y_h,P_{i+2}y_h$. Modulo the corresponding ordinary lines of $j$ these have full required rank on an open, by the common-row witness below. Pick bases of that full pivot kernel and divide the remaining rows by $\theta$ as in G49A. At an even source this leaves one derivative per evaluation, at an odd source none. The coefficient kernel after the slope divisions depends on the middle data, not on the slopes.

At even sources separate nonempty assigned groups by taking $t_h=\lambda_G+\eta u_h$ for label $h$ in group $G=A,B$, with distinct general centres and within-group nodes. Take $v_{h,G}=\eta v_h$, all other partial velocities zero there. Let $\eta$ tend to zero after the preceding limits. The normalized divided differences between groups vanish, and each derivative is supported only at its assigned target. The unscaled ordinary rows at all exterior targets remain. This is the slope collision of SECTOR §1 after the genuine **two**-full-target normalization; no proportionality kernel was assumed independent of the omitted label.

Fix a target $g$ with a nonempty assigned cluster of $p$ labels from source $i$. Specialize its two full quotient maps on $U_i$ to have first row $\mathbf1$ in the chosen basis, and all other rows independent together with it. Their common kernel is a line $W$ in the ones kernel, which can be chosen freely, supported on the $p$ assigned coordinates. This is possible because $d_i=1$; $p\ge2$ ensures a nonzero such line. The corresponding normalized kernel at every label $j$ is $W$ with that entry omitted: proportionality to the $j$th full vectors forces the same factor in the two maps by their common row, and subtraction of that multiple of the mark gives the assertion. A coordinate vector is never in $W$. The analogous specialization with zero common kernel gives the odd-source full pivots. All these pivot tests separately are nonempty opens of the original common parameter family.

At this single recipient the projected $Y_h=P_g y_h$ for source $i$ are free, since $P_g$ is distinct from its own and both full maps. The isolated cluster therefore gives precisely the ordinary and original G49A tests
$$
 Y_j\otimes z_j,\qquad
 \left(\sum_{h\in G}w_h\,\frac{v_h-v_j}{u_h-u_j}Y_h\right)\otimes z_j,
               \qquad w\in W,
$$
with arbitrary diagonal completion by the ordinary and free projected third vectors. At an odd target $p=p_A\ge2k-2\ge K_g+3$ since $K_g\le k+2$. Apply the original normalized cubic-root theorem with $M=p$, all labels selected, $d=1$. At an even target $p=2$ or $3$, $\ell_g\ge5$; take independent third vectors and linear velocity. The derivative then has middle vector $\sum w_hY_h$ modulo the ordinary, independent of each individual $Y_j$ for generic $Y$ and a sum-zero line with all entries nonzero. Thus in both cases the rank is $\min(2p,K_g\ell_g)$.

The remaining ordinary columns of this source are free of that specialized test, because $W$ is supported in the cluster. They increase rank one by one up to saturation with their free third marks. This gives a nonzero minor involving only this source's rows. Perturb into the open where $P_g|_{U_u}$ is onto for every other exterior source $u$, possible by $M_u\ge K_g$ and genericity of the independent maps. Those other sources contribute ordinary rows only here. Their ordered bases have not been used by the preceding minor, even if their **maps** were used: each projected list can be any general surjective matrix, by changing its basis inside the fixed kernel. The exterior third marks are independently free modulo the removed own and full-incoming third space. Thus these additional arbitrary ordinary products complete the rank by the exact budget in §1. With no active source the same argument uses only ordinary products.

All these single-receiver witnesses imply nonempty rank opens after the limits in the common irreducible family of maps, ordered bases, slopes, velocities and third marks. Intersect them and the full-pivot opens. The limiting row supports are disjoint across targets, so the full rank lifts through the three limits to an actual tangent minor. Its integer coefficients and degree at most $2abc$ give the H3 grid witness by coordinatewise interpolation.

**O.** This lemma does not assert the cases $b<27$ or other values of $E$.
