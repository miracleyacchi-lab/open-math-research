# Density diagnostics for the fresh-axis H3 path

Use the exact perfect-path subspaces $S_\ell\subset Q$ of FRESH-AXIS. The statements below are rigorous lower-rank diagnostics; they do not assert its full scalar determinant.

## All-subspace necessary density and its limitation

A necessary condition for $\sum_\ell S_\ell\otimes y_\ell=Q\otimes B$ at the perfect budget is, for every subspace $U\subset Q$,
\[
 \sum_\ell\dim(S_\ell\cap U)\le b\dim U. \tag{D}
\]
Indeed the arrangement must be a direct sum at the exact total dimensions, and these intersections all land in $U\otimes B$. Equivalently $\sum_\ell\dim(\operatorname{im}(S_\ell\to Q/U))\ge b\dim(Q/U)$. This is exactly absence of a shrunk subspace for the associated matrix space: the image-space of $X\subset\bigoplus_\ell S_\ell$ under all coefficient matrices is $(\sum_\ell\operatorname{pr}_\ell X)\otimes B$. For $U=\sum_\ell\operatorname{pr}_\ell X$ one has $\dim X\le\sum_\ell\dim(S_\ell\cap U)$; conversely apply the map to $X=\bigoplus_\ell(S_\ell\cap U)$ for any violating $U$.

For the failure of sufficiency in general, see [DENSITY_COUNTEREXAMPLE](DENSITY_COUNTEREXAMPLE.md).

## Every whole-owner coordinate cut passes in the actual H3 arrangement

For any owner subset $K$, take $U$ to be the image of $\bigoplus_{i\notin K}G_i$ in $Q$. Write $k=|K|$. For each exception replace its support $N_j$ by $N_j\cap K$; let $v_K$ count the nonempty restricted supports, $A_1$ those of size one, and $B_1=v_K-A_1$ the multi-owner supports. Let $n_i\in\{0,1,2\}$ count singleton restricted supports at $i\in K$, and let $D_2$ count $n_i=2$. Then $\sum n_i=A_1$, $\sum n_i^2=A_1+2D_2$. The restricted $t$ rows remain independent by the same at-most-two-lines argument, so $\dim(Q/U)=k(a-s)-v_K$.

Before the restricted exceptional rows are factored out, an owner label $\ell\in I_i$ contributes $k$ radial dimensions with an increment of $g-1$ if $i\in K$, and $s-1$ if $i+1\in K$, where $g=a-s$. The offset at $i$ counts replacement of a baseline radial line by the full $G_i$ even though that baseline line would vanish there before replacement. As before only restricted exceptional rows supported in $\{i,i+1\}\cap K$ can be lost. Their coefficients from singleton supports at $i$ contribute $n_i$ lost dimensions. For the remaining rows touching $i+1$, their images in $A/(U_i+U_{i+1})$ have rank the minimum of their number and $a-2s$, by genericity, so no additional loss if $a\ge2s+2$. Otherwise at most one extra dimension is lost, and only if two such rows touch $i+1$. At least one of those two supports is singleton since their original supports cannot share both owners. Consequently the owner-label loss is at most $sA_1$, plus at most $s(A_1-D_2)$ when $a=2s+1$ (one extra per successor with at least one singleton).

An exception label with empty restricted support contributes just its $k$ radial lines and loses no exceptional row. With singleton restricted support at $i$ it contributes $k+g-1$ pre-quotient dimensions and loses $n_i$: only restricted exceptional rows supported there can survive the outside-owner projection. With multi-owner support it contributes $k+a-1$ pre-quotient dimensions, and its own row is lost. Any other row that could also be lost must be a singleton inside its support, since distinct exceptions' supports meet in at most one owner. This bounds the summed extra loss over multi-owner labels by $A_1-2D_2$: each singleton row can occur in at most one such count, and owners with two singleton rows meet no multi-owner support.

Combining the above counts, the sum of projected label dimensions minus $b\dim(Q/U)$ is at least
\[
 Lv_K-kY-(2s+1)A_1
 \quad\text{if }a\ge2s+2;
\]
if $a=2s+1$, subtract at most $s(A_1-D_2)$ more. For example the baseline of all labels was $k(r+s(a-2))$, whose difference from $bk(a-s)$ is $-kY$ by $E=sL+Y$. The owner losses $sA_1$, the singleton losses $A_1+2D_2$, and the multi-owner extra losses at most $A_1-2D_2$ give the stated coefficient.

Each active exception interval contributes $L$ to $Lv_K$, and its intersection with the union of supporting owner intervals contributes to $kY$. On a singleton support the latter length is at most $Y$, so $Lv_K-kY\ge (L-Y)A_1=JA_1$. Since $J\ge s(s+1)+1$, this proves nonnegative surplus in both cases: for $a=2s+1$ the strict $a\ge4$ gives $s\ge2$ and $J\ge3s+1$. No parity or residue restriction is used. Hence no whole-owner coordinate cut exhibits a shortage, including disconnected $K$. Mixed subspaces of $Q$ and the possible difference between scalar determinant rank and (D) are not settled.
