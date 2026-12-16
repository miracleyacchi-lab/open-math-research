# Braided satellite groups with one parity contact

**M.** This is a genuine single-full-pivot construction. It replaces a forbidden-residue restriction by arbitrarily many **pairs of ordinary middle columns** crossing in a shared slot. No regular cluster is treated as a free space of its expected dimension without a rank theorem.

Use FIRST_GAP §1 (cyclic full-pivot quotient, actual differences) and CUBEROOT.md (the original normalized polynomial-bin rank, not an augmented test). Work over $\mathbb C$ in strict long-third H3. Write $L=a+b-2,\ R=\lceil abc/(L+c)\rceil,\ \sigma=RL-c(ab-R)$. For cyclic positive counts $M_i<b$ summing to $R$ put
$$
 K_g=b-M_g,\quad d_i=M_i-K_{i+1},\quad \ell_g=c-M_g-M_{g-1},\quad
 N_g=R-M_g-M_{g-1}.
$$
Assume $a\ge5$, $\min M_i\ge K_+=\max K_g$, $1\le d=\min d_i\le D=\max d_i$, and $K_-=\min K_g$. Choose integers $\sigma_g\ge0$ summing to $\sigma$ and
$$
 Z_g=K_g\ell_g-N_g+\sigma_g,\qquad
 y_i-y_{i-1}=M_i d_i-Z_{i+2},\qquad
 y_i=q_i d_i+r_i,\quad 0\le r_i<d_i .
$$
The primary and secondary destinations of $i$ are $A=i+2$ and $B=i+3$, with derivative deliveries $M_i d_i-y_i$ and $y_i$ respectively.

Choose a common list of group sizes $w_1,\ldots,w_m$ and total $W=\sum w_h$ such that
$$
 2\le w_h\le\min(d+1,K_--D-1),\qquad
 \sum_h w_h(w_h-1)\ge D+1,\qquad q_i\ge W\text{ for all }i.
$$
For each donor put $s_i=d_i-r_i$, $u_i=s_i\bmod 2$, $p_i=M_i-q_i-1-u_i$. Require $p_i\ge K_++3$. At receiver $g$ put $i=g-2,\ j=g-3,\ K=K_g$ and
$$
 v_g=\left\lceil (q_i+1-W+p_j)/K\right\rceil,\qquad
 \ell_g^\circ=\ell_g-(q_j+1)-u_i-u_j-v_g.
$$
The sufficient receiver conditions are
$$
            \ell_g^\circ>0,\qquad K\ell_g^\circ+\sigma_g\ge p_i(d_i+1).
                                                               \tag{1}
$$
Then the actual affine tangent sum spans dimension $abc$, hence the bounded integer-grid H3 conclusion follows.

## 1. Genuine normalized derivatives

Write $Y_i$ for the raw middle columns, $P_g$ for the quotient by $Y_g$, $Q_g$ for the third quotient by the own and full-incoming third columns, and $W_i=\ker(P_{i+1}Y_i)$ of dimension $d_i$. The subscripted plane $W_i$ is unrelated to the integer $W$. For each exterior label there is an ordinary row $P_g y_{iv}\otimes Q_g z_{iv}$. At an evaluation $v$ the residual derivative rows of FIRST_GAP (1) for $w\in W_i$ have joint components at $g=A,B$
$$
     \left(\sum_{j\ne v} w_j\,\frac{V_{jg}-V_{vg}}{U_j-U_v}P_g y_{ij}\right)
           \otimes Q_g z_{iv}.
$$
All other partial velocities are zero. On a common open every $d_i$-coordinate restriction of $W_i$ is invertible by the complementary full minors. We use the following slopes and two-component velocity vectors at donor $i$, with coordinate vectors $E_A,E_B$. Parameters $\epsilon,\rho$ tend to zero in that order after the actual full and partial limits.

* The $p_i$ core labels have $U=\epsilon^6 t_v,\ V=\epsilon^3 b_v E_A$, with distinct generic nonzero $t_v$ and generic scalars $b_v$.
* If $u_i=1$, a single parity label has $U=1,\ V=E_A$.
* A single near satellite has $U=\epsilon^{-1},\ V=\epsilon^{-2}E_B$.
* There are $q_i$ far satellites, including the $W$ grouped ones. For each group of size $w_h$ take its own distinct nonzero center $\gamma$ and use
$$
 U_j=\gamma\epsilon^{-3}+\epsilon\rho^{w_h-j},\qquad
 V_j=\epsilon^{-2}E_B+\epsilon\rho^j E_{\alpha_j},
 \quad j=1,\ldots,w_h,
$$
with $\alpha_j\in\{A,B\}$. Each ungrouped far satellite has its own further distinct nonzero center and $U=\gamma\epsilon^{-3}, V=\epsilon^{-2}E_B$.

All slopes are distinct for sufficiently small nonzero parameters. Drop the donor subscript temporarily.

**Core.** The internal terms have common scale $\epsilon^{-3}$; all other terms are at most of order $\epsilon^{-1}$. Scaling leaves exactly the original normalized rank system on the $p$ core labels at $A$ using $W_i$ restricted to that core. This restriction has dimension $d_i$ by full spark.

**Parity label.** The near satellite contributes the sole term of order $\epsilon^{-1}$ at $B$. Extract it with one kernel vector and scale. On the remaining $d_i-1$ vectors vanishing at the near satellite, core terms tend to their unweighted combination at $A$ and far terms vanish. The core restriction is injective, so this is a list of $d_i-1$ independent coefficient vectors. Together this evaluation gives one secondary and $d_i-1$ primary derivatives. Its ordinary column is a distinct coordinate at either target.

**Near and ungrouped far satellites.** At the near evaluation the leading terms, of order $\epsilon^{-1}$, come from the core and possible parity label at $B$, with common scalar. At an ungrouped far evaluation the same holds at order $\epsilon$ with scalar $1/\gamma$. Cross-center satellite differences are zero or of order $\epsilon^4$. Thus the list at $B$ has $d_i$ independent coefficient vectors supported on core and parity labels, independent also of the satellite's own ordinary coordinate.

**Grouped far satellites.** At evaluation $v$ within a group, internal divided differences have order one in $\epsilon$ and all external terms vanish. Restrict the kernel vectors to the $w_h-1$ other group indices, taking unit coordinate vectors there; this is possible since $w_h-1\le d_i$. The resulting rows after the $\epsilon$ limit are separate internal columns. As $\rho\to0$ the factor for $j\ne v$ has leading term $-\rho^{j+v-w_h}E_{\alpha_{\min(j,v)}}$. Normalize by its signed power. On the remaining kernel vectors vanishing on the other group indices, first divide by $\epsilon$ before the $\epsilon$ limit. Just as for ungrouped far satellites, this gives $d_i-w_h+1$ independent combinations on core and parity labels at $B$. Hence the two lists and the ordinary coordinate have disjoint supports except within the independent combinations themselves.

Both directed contacts of a pair $\{j,v\}$ go to the same color. Thus the group can send to $A$ any even count from $0$ through $w_h(w_h-1)$ by subset sums of $2,4,\ldots,2w_h-2$. Across groups send exactly $s_i+u_i$ to $A$, possible by the group bound and parity. All $q_i+1$ satellite evaluations together give $(q_i+1)d_i-(s_i+u_i)$ at $B$. The parity label adds $u_i$, giving precisely $y_i$. Each derivative obtained in this construction has zero components at every other receiving block.

## 2. Simultaneous receiver proof

Fix target $g$ and write $i=g-2,j=g-3$. The tests below are nonempty rank opens, not independent substitutions of incompatible projected data.

At $g$ specialize the third projections of the $q_j+1$ secondary satellites from $j$ to distinct coordinate slots, together with their ordinary rows. Overlay the $W$ grouped primary satellite labels from $i$ injectively on these same slots, including their ordinary rows even when no primary derivatives are requested there. This is possible since $q_j\ge W$. A secondary slot uses at most $D+1$ middle columns, while its overlaid primary uses at most $w_h$, including all its assigned internal columns and its ordinary column. Their sum is at most $K$. Use separate further slots for the parity evaluations of $i,j$ when present. The primary parity slot uses $d_i$ columns and the secondary parity slot uses two. All remaining exterior ordinary labels of these two donors except the primary core number $q_i+1-W+p_j$; assign these in batches of size at most $K$ to $v_g$ separate slots. No label is assigned twice at this receiver, and all exterior third projections are free for this one test.

For each such slot the coefficient vectors at a single donor are independent by §1 (or are distinct coordinate vectors in an ordinary-only batch). The joint projected vectors are independent generically, as follows. First take $Y_g,Y_{g-1}$ generic. With $P_{g-1}Y_i$ fixed generic we can vary $P_gY_i$ freely: add arbitrary columns in $\operatorname{im}Y_{g-1}$, whose projection onto the $K$-space is surjective since $M_{g-1}\ge K$. This keeps all of donor $i$'s coefficient lists fixed. Each slot rank for $i$ is therefore a nonempty open. In addition $P_gY_i$ has full row rank since $M_i\ge K$. After this choice, fix $P_iY_j$ generic and similarly vary $P_gY_j$ freely by adding columns in $\operatorname{im}Y_i$. The list of $j$ in each slot can now be projected independently modulo the already placed columns of $i$, since the total capacity holds. These finitely many nonempty opens intersect. The generic full-column and full-pivot requirements are restored on the same open parameter family.

Project away these entire occupied slots, leaving third dimension $\ell_g^\circ$. We did not count the unused parts of these slots as attained rank. The primary core rows in this quotient have rank
$$
          \min\{p_i(d_i+1),K\ell_g^\circ\}.
$$
Indeed with $Y_g,Y_{g-1}$ fixed generic, the maps $P_{g-1}Y_i$ and $P_gY_i$ can be prescribed independently as above. Thus $W_i$ is a general $d_i$-plane and its restriction to the $p_i$-coordinate core is a general $d_i$-plane there (the projection of the Grassmannian on the injective chart is dominant). The projected core columns, scalars, slopes and projected third labels are independently general. CUBEROOT applies with its label count $p_i$, all labels selected, $p_i\ge K+3$, $d_i+1\le K$. Its witness with the coefficient plane in the ones kernel also gives a nonzero rank open for the unrestricted coefficient plane, simply by inclusion and openness. The slot rank and projected core tests hold together on the common raw parameter space. By (1) the only loss from the intended row count is at most $\sigma_g$.

The $N_g-M_i-M_j$ exterior ordinary labels of all other donors are genuinely free for this receiver test: the displayed foreground uses only owners $g,g-1,i,j$ and their factors. Vary the remaining ordinary products to complete the span up to saturation, since decomposables span the residual space modulo any fixed subspace. Before the possible loss, the count including these products is
$$
        N_g+M_i d_i-y_i+y_j=N_g+Z_g=K\ell_g+\sigma_g.
$$
Thus the target fills. Each receiver argument witnesses a nonzero minor in the same irreducible original parameters; different slot specializations need not themselves agree. Intersect the finitely many opens with the full-pivot and basis opens, using rational charts where kernel bases are chosen. All derivative extractions precede the corresponding limits in §1. The true tangent span therefore has full rank by reversing the degenerations of FIRST_GAP. A nonzero maximal integer polynomial minor has degree at most $2abc$, giving the bounded grid witness by coordinatewise interpolation.

## 3. A convenient uniform gate

Take the balanced cyclic floor increments of $R/a$ for $M_i$, and of $\sigma/a$ for $\sigma_i$. Write $m_0=\min M_i,\ M_+=\max M_i,\ t=c-L$. Assume $a\ge25,\ 0<t\le b$ and $d\ge1$. The discrepancy primitive $C_i-C_{i-1}=M_i d_i-Z_{i+2}$ has oscillation at most $2b+a+t$ as in HALL_WINDOW §2, by the displayed binary primitive there. This bound needs no width restriction: its three coefficients are nonnegative because $2\lfloor R/a\rfloor-b\ge0$ when $d\ge1$, and twice that integer is at most $t$ by rounding. Take
$$
 y_i=C_i-\min C+WD,\quad
 T=W+\left\lfloor\frac{W+2b+a+t}{d}\right\rfloor,\quad
 V=\left\lceil\frac{M_++T-2W}{K_-}\right\rceil .
$$
Since $D-d\le1$, one has $W\le q_i\le T$, hence $v_g\le V$. In addition to the group conditions it suffices to have
$$
 m_0-T-2\ge K_++3,\qquad
 (a-3)m_0+W+2\ge(T+1)(K_+-d)+K_+(2+V).             \tag{2}
$$
The first implies $p_i\ge K_++3$ and $\min M_i\ge K_+$. To check the second, direct expansion gives
$$
\begin{aligned}
 K\ell_g^\circ-p_i(d_i+1)+\sigma_g
  ={}&N_g-M_i+q_i+1+s_i+u_i(d_i+1-K)\\
     &-q_j(K-d_j)+r_j-K(1+u_j+v_g).
\end{aligned}
$$
Now use $N_g-M_i\ge(a-3)m_0$, $s_i\ge1$, and $r_j\ge0$. Finally $\sigma_g\le\lceil(2L+t)/a\rceil\le5b/a+1$ and $K_+\ge b/3-1/a$ from $R/a<b(2/3)+1/a$ (with weak inequality at the unrounded endpoint). Thus $p_i(d_i+1)>\sigma_g$ and (1) also forces $\ell_g^\circ>0$. This proves the gate.
