# Euclidean variable deficits: dropping the one-turn restriction

The variable-deficit theorem extends as follows. In its notation, for every $0\le j\le d$ write
\[
 jL=Q_jJ+R_j,\quad 0\le R_j<J .
\]
Thus $Q_1=q,R_1=R$ remain the original quotient and remainder. Replace the theorem's gate by
\[
 2\le d\le s/50,\qquad 12d\le G_d^*=J-R_d\le(Q_d+1)w .
\]
There is now **no** assumption $dR<J$. The following are all changes to its proof.

Use $u=Md+e$, the same groups, and
\[
 m=\lceil(MR_d+R_e)/J\rceil,\quad n=M-m,\quad
 p=MQ_d+Q_e+m=\lceil uL/J\rceil .
\]
Here $M>0.49J/d$ and $n\ge MG_d^*/J-2>3$. Give regular targets $Q_d$ private groups for the first $m$, and $Q_d-1$ otherwise; the optional group takes $Q_e-1$. Base demands are $(Q_d+1)w-G_d^*$, $K=Q_dw+R_d$ (decrease by $X$ at $Z$), and optionally $Q_ew+R_e+X$. Total remains $uL-p(J-w)$. The optional demand may now exceed $K$, but every demand is at most $2dq\,w+J$ since $Q_j\le2dq-1$ and $X<w$. Both the optional and $Z$ demands remain at least $w$. All exceptional star and odd-pair choices therefore work unchanged.

Use $A_0=2dq+J/w+1$. In the tiny case $D=G_d^*-Q_dw>0$, we have
\[
 m/(n-1)\le(R_d+6d)/(G_d^*-9d),\quad
 (D+1)/(G_d^*-9d)<0.35,
\]
because $M>J/(3d)$ and $Q_d\ge2$. The excess per eligible bin is at least $(Q_d-1)(w-2)+R_d-3-2(R_d+1)/w\ge0.95(R_d+6d)$. Thus the same proof gives more than half still active and $1+2(M+1)/(n-1)\le6A_0$ incidences in the shortfall stage. The new demand bound gives the same $10A_0,12A_0$ total incidence estimates. For matching $A_0/(qJ)\le(2d+1)/J+1/w<1/250$, and $Q_d\le2dq$ private donors per receiver suffice for both forbidden-degree bounds (use $9+4dq$ and $24A_0+2$).

The fixed-label count now satisfies
\[
 r-N\le 2s+2dqt+12A_0s+3
 \le34qds+12Js/w\le0.805L\le L-4s
\]
since $d\le s/50,\ w\ge(0.98s)^2,\ s\ge100$. Replace the varying-ratio lower bound by $ab/3-(2d+3)b-8dab/J>0$ using $Q_d\le2dq$. All other normalized rank, tangent and interpolation steps are identical. This proves the extension.

For example $(343,261088,334267)$ gives $s=150$, $J=174191$, $R=87238$, $q=1$. The original $q+1$ gate and the $d=2$ gate both fail. But $d=3$ has $Q_3=4$, $G_3^*=86668\le5\cdot148\cdot147$, and $u\bmod3=1$. The replay checks allocations and source permutations in two such strict cases; it does not purport to verify the geometry or solve the unrestricted problem.
