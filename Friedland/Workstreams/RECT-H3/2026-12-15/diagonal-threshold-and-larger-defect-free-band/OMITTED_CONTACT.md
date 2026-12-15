# Projection of real dependencies to the omitted contact velocities

Let $L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r$ be as in strict rectangular H3. At the generic point of a hypothetical defect let $\nu,\sigma,m$ be the nullity, rounding excess and pair contact-radical dimension. Put
$$
 d=\lfloor2E/L\rfloor,\qquad
 N=\lfloor c/2\rfloor d+(c\bmod 2).
$$
Then
$$
 \nu+\sigma\le (r-N)m.
$$
The bound holds with no condition on $p$, noncontainment, or $k$. Indeed $E=\lfloor abL/(L+c)\rfloor\ge L$ by $c\le ab-L-2$. Thus $d\ge2$, and $2E/L\le 2ab/(L+c)<a$. Also $N\le cE/L\le r$.

For generic marks, the following subspace sum is direct, written as full affine tangent spaces at $N$ selected labels and only $x_i\otimes y_i\otimes C$ at all remaining labels. To prove this split $C$ into two-dimensional groups and one extra line if needed, assigning the selected $z_i$ with $d$ labels per two-group and one per singleton. Each group receives the ordinary local tangents at its own labels and all other labels as exterior $x_i\otimes y_i$ times the entire group. Projection to the groups splits only the third variations, so it is enough to prove directness in each group. As usual these are finitely many open conditions on one irreducible data space and may be witnessed separately.

For the singleton one tangent leaves $(a-1)(b-1)$ exterior cells and $r-1$ fit. For a two-group put the $d$ own pairs at coordinate diagonal cells with distinct lines for the third vectors. These tangents are in direct sum. The upper $d\times d$ block is full, the $(a-d)\times(b-d)$ opposite block is empty, and each remaining cell in the two strips contains one line, determined by its interior row or column label. The number of exterior labels to pack is $r-d$, and
$$
 r-d\le\left\lfloor\frac{2ab-d(a+b)}2\right\rfloor
$$
by $dL\le2E$. We describe a packing to this capacity; any subset remains independent.

Fill the empty block first by one exterior pair per cell. In a $d\times n$ strip, two cells of distinct row labels in one column are handled by one pair (sum of those rows times the column), since the two quotient lines are detected independently. If $d$ is odd, pair the first $d-3$ rows this way. In the remaining three rows and any two columns use the three exterior pairs
$$
 (e_1+e_2,f_1),\qquad (e_2+e_3,f_2),\qquad
 (e_1+e_3,f_1+f_2).
$$
The first two handle four cells; the last pair handles the remaining two with distinct lines. A last unpaired column leaves just one spare cell, of any chosen row label. Transpose the construction in the other strip. If both have a spare cell, choose their interior labels distinct and use the product of their summed row vectors and summed column vectors. Its two additional cells are in blocks already full; the two desired cells therefore give two independent dimensions. This achieves the claimed capacity.

Every true tangent relation projects into the pair velocities of the $r-N$ omitted labels, each in $J_i$ by the contact lift. If these velocities are zero, the relation lies in precisely the direct sum just proved and must vanish. Since the true dependence dimension is $\nu+\sigma$, the estimate follows. There is no assumption that the $J_i$ are independently chosen general subspaces. By symmetry the same assertion holds for any chosen third axis with $E\ge L$, using $d=\min(a,b,\lfloor2E/L\rfloor)$ in the permuted notation.

In the original range $E=L$ gives zero right kernel immediately because $K_i=0$; this is not a strictly defective case.
