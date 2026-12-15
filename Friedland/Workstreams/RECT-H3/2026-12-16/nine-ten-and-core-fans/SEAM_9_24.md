# Extending nine through twenty-four owners to the upper side of the second seam

**M.** In the setting and notation of the companion nine-through-twenty-four theorem, $9\le a\le24,\ b\ge600$, assume
$$
 3b/4\le t=c-L,\qquad c\le2L-6,\qquad L=a+b-2 .
$$
Then genuine critical tangent rank and the H3 integer-grid conclusion hold. The proof only uses the established projected-slot branch of GATES, the deficient-core argument of that companion §4, and their pinned inputs.

Use balanced owners, slack and cyclic sums of SEVEN §1. If $h=0$ take G49B and otherwise use the notation of the companion. We have $t\le b+a-8\le1.027b$, and by critical rounding
$$
 D>\frac{.75b}{2+44/600+.75}-2\ge.262b,\qquad
 D<b/3+2/a,\qquad m\ge378.
$$
Indeed at the upper endpoint $t\le L-6$ we have $t/(2L+t)<1/3$. Put $\bar K=E/a,\ \Delta=3\bar K-b$. Then
$$
 \frac32<\frac{6b}{3L-6}-\frac3a<\Delta
 \le\frac{b(.25b+a-2)}{2.75b}<.105b .
$$
The lower bound follows since $6/(3+60/600)-3/9>3/2$. In particular $K_{i+2}>d_i$ because the three consecutive balanced widths sum to an integer differing from $3\bar K$ by less than one. Also $K_{i+3}>d_i$. To verify the latter write $K_i=k+v_i$ with $k=\lfloor\bar K\rfloor$, average $\alpha=\bar K-k$ of the binary $v_i$, and $s=b-3k$. We need $v_i+v_{i+1}+v_{i+3}\ge s+1$. For $s\le-1$ this is immediate. For $s=0$ we have $\alpha>1/2$, so every adjacent pair includes a one. For $s=1$, $\alpha>5/6$, so every four consecutive bits contain at most one zero. Larger $s$ is impossible by $3\alpha-s>3/2$. We will also use $K_g-d_j\le\Delta+2$ for $j=g-3$ by adjacent balance.

A tighter discrepancy bound comes directly from the three coefficients in SEVEN (1). They are $m+D,\ 2m-D-1,\ m+y+a-3$, all positive with sum $B=2b+t+a-4$. Each sawtooth has range at most $1-1/a$ and mean minus minimum at most $(1-1/a)/2$. The binary term and slack together have oscillation at most 4. Consequently
$$
 \max C-\min C\le(1-1/a)B+4,\qquad
 \operatorname{mean} C-\min C\le(1-1/a)B/2+4 .        \tag{1}
$$
Use $y_i=C_i-\min C+\lambda$ in the usual division by $d_i$.

If $t\le.85b$, take $\lambda=0$. Then $q_i\le12$ by (1), $D/m\le.461$, and $p_i\ge m-13\ge2d_i$. At all targets $p_i\ge\ell_g$ since $\ell_g\le.85m+a+.85+.85(a-2)/2.85\le.85m+32$. If the core at a mixed satellite fails to span, its deficiency is at most $q_i+1\le13$; use the companion §4 proof, since the primary regular tests fill that quotient. This endpoint works equally in the projected-slot branch.

If $t>.85b$, then $D>.85b/(2+44/600+.85)-2>.287b$. Allow $0\le\lambda<D$, and let $Q_i$ be the maximum resulting $q_i$. By (1) and $B\le3.061b$ we have
$$
 Q_i\le(1-1/a)B/D+4/D+1<12,\qquad
 \sum_i(Q_i+1)\le24\left(\frac{(23/48)\,3.061+4/600}{.287}+2\right)<172<D .
$$
Hence one can avoid residues $1,\ldots,Q_i+1$ at all owners. Whenever mixed this gives $p_i-d_i+r_i=K_{i+1}-q_i-1+r_i\ge K_{i+3}>d_i$, as required by GATES.

In either case $p_i\ge m-13\ge K_g+5$. Put $i=g-2,\ j=g-3,\ q=q_j,\ \ell_*=\ell_g-q-e_j,\ P=p_i+e_i$ and
$\delta=N_g-p_i-q-e_i-e_j-\sigma_g$. By (1) of the companion (the direct substitution, valid here too) we have $\ell_g\ge.75m$, so $2P\le5\ell_*$. Furthermore
$$
 \delta\ge(a-3)m-.70m-25\ge(a-3)K_g
$$
by $\sigma_g\le(3.027b+44)/a+1$. Since $K_g\le m,\ K_g-d_j<.105b+2<.175m$,
$$
 K_g\ell_*-Pn_i
 =\delta-r_i-q(K_g-d_j-1)-e_j(K_g-r_j-1)
 \ge \delta-2m-12\cdot.175m>0 .
$$
All projected-slot and symmetric completion hypotheses have been verified, including the unmixed option. Reversing the genuine perturbations and applying the same grid interpolation proves the assertion.
