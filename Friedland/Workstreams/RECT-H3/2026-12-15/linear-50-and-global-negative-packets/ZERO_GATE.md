# Allowing zero-to-one-packet cluster demands

Retain the notation and dependencies of the wide free-exception-count paper. **For $s\ge100$ and $Y\ge W$, the original H3 follows if there exists**
\[
 1\le m_0\le s-20,\qquad
 m_0L\bmod Y\le\lfloor m_0L/Y\rfloor W. \tag{Z}
\]
This removes one full packet from the old gate, including exact zero-demand small clusters. In particular the residue-free width improves to $Y^2+WY\le(s-20)LW$ (and so every negative format with $L\le(s-21)W$ by the existing $Y<W$ cases). Increasing the packet tolerance alone does not cover the separate residual perfect family.

## 1. A four-destination genuine packet

An $s$-label source can send one reserved undirected edge and **three** ordinary directed pieces of any nonnegative even lengths summing to $W-2$. It suffices to partition the $\binom{s}{2}$ undirected edges into desired sizes $1,a,b,c$. Use binary hierarchical partitions: split the labels into two blocks and give their whole cut to one destination, then recurse independently within the two blocks. This has genuine leading-order realization: assign each parent block's two children distinct multiples of its cut vector at the corresponding small-parameter order, and add all lower-level directions at higher orders. The first difference for two labels is precisely their cut direction; dividing the crossed tangent difference by that power gives both directed columns. The unit direction may be a sum of two third coordinate vectors.

For $s=6$ the following exact finite certificate gives all sizes $a\le b\le c$, $a+b+c=14$: initialize $S_1=\{(0,0,0,0)\}$, and for $n=2,\ldots,6$ take all sorted vectors of the form $u+v+ij e_k$, $i+j=n$, where $u,v$ independently permute a vector in $S_i,S_j$ and $k$ is any of four positions. The successive cardinalities are $1,1,2,6,17,50$; all sorted vectors with a one entry and sum 15 belong to $S_6$. The accompanying checker verifies the base exhaustively. For $s\ge7$ one of the three ordinary pieces has at least $s-1$ undirected edges since $(\binom s2-1)/3\ge s-1$. Assign its cut from a singleton to all other labels there; the remaining problem is the inductive one on $s-1$ labels. This proves the packet theorem; no infinite recovery is inferred from testing numerical examples. Unused edges may be directed arbitrarily and ignored.

## 2. Cluster budgets and shared units

The integer cluster construction of FREE-COUNT still partitions the exceptions into groups of size $m_0$ plus a possible remainder, giving that remainder size $h+1$ first if noncyclic. For cyclic allocation use demand $P_i=W$ throughout. Otherwise if a lower size $h=\lfloor m_0L/Y\rfloor$ has total ordinary demand $C=hW-A\ge W$, allocate as before. If $0\le C<W$, put the whole $C$ on one owner and zero on the others. Call these latter clusters small, including their zero case; every such cluster has only one possibly active ordinary owner. All other positive owner demands are in $[W,W+Y]$. As before at most one odd demand occurs per cluster, and its total is at most $kW+Y$. Also $h\ge2$ when noncyclic: $h=1$ requires $m_0=1$ and $A=J>W$, contradicting (Z). A nonzero remainder otherwise has upper size at least two. In particular there are at most $c/2$ clusters when noncyclic.

Pair odd owners, adjusting each by minus one, rounding up a single unmatched if necessary. Let $B$ count the resulting shared edges and $d_i$ the now-even ordinary demands. Put $T=W-2$. As in NEGATIVE_BEYOND allocate $z_i$ single ordinary units in the range $0\le z_i\le\lceil d_i/W\rceil$, using exactly $\max(0,(\sum d_i-cT)/2)$ of the $c-B$ nonbridge units and leaving $D_i=d_i-2z_i\ge0$. Thus $\sum D_i\le cT$, and a regular owner's positive list still has length at least $T$ because $d_i\ge W$. A small owner may also have no positive list left. Let $n_0$ be the number of positive $D_i<T$. Only small clusters can contain such a list.

Order the regular lists in cluster order, and for each tiny list insert it after one further block of $T$ units of that regular stream. There is enough regular stream for all these spacers. Indeed before unit allocation $\sum d_i\ge cW-L-2B$ by $vL-cY<L$ in the noncyclic case. The exact choice of units gives $\sum D_i=\min(cT,\sum d_i)\ge cT-2B$ since $c>L/2$. Each tiny list has at most $T-2$ units, so the regular length is at least $(c-n_0)T-2B+2n_0\ge n_0 T$, using $n_0\le\#\mathrm{clusters}\le c/2$ and $2B\le\#\mathrm{clusters}$. When no tiny list exists no spacers are used.

Tile this stretched stream by length-$T$ templates. Each tile touches at most one tiny list because consecutive such lists are separated by a full $T$. It touches at most two distinct regular owners because it cannot cover a whole middle regular list together with positive even portions of two others. Thus it serves at most three ordinary owner lists, at most two in any one cluster. An ordinary interval of length $D$ spans at most $2D+T$ units after the insertions. In particular the number of tile contacts of a regular owner is at most $2D_i/T+3$ and of an entire regular cluster at most $2\sum D_i/T+3$ by preserving regular cluster contiguity before insertions. A tiny cluster has at most two tile contacts. Together with ordinary free units, this gives at most $(4P_i/W+5)$ incident templates per regular owner, at most six per small-cluster owner (there is just one possibly positive; its list has length at most $W$ even if rounding makes its list regular), and at most $5k+4Y/W+5$ per cluster. These bounds follow from $d_i\le P_i+1$, at most one increment per cluster, and the unit bounds $z_i\le\lceil d_i/W\rceil$.

## 3. Clean assignment

Pair endpoints across distinct clusters (there is at most one endpoint per cluster). Place their $B$ shared units on distinct templates, avoiding every tile touching their two clusters. This is greedy: any cluster touches at most $5K+4Y/W+5$ tiles for $K=(s-20)L/Y+1$, and $c-B>10K+8Y/W+10$. In the noncyclic case use $B\le c/4$; in the cyclic case $P_i=W$ and $B=0$.

Now match ordinary free units to the remaining slots, disallowing placement when the template already touches two distinct owners of the unit's cluster. Each template disallows at most one cluster (at most three tile owners). A cluster has at most $k+\sum d_i/W$ ordinary free units and loses at most $5K+4Y/W+5$ slots. Since this maximum loss plus demand is below $c-B$, Hall holds for a selection from one cluster. For a selection from several clusters, their slot union is all $c-B$ slots and there is again Hall. Each template still touches at most two owners in any one cluster. Their unit and three ordinary pieces are furnished by §1.

Finally match templates to actual source groups, excluding for an ordinary destination its own cluster and its partner cluster if paired, and for the bridge both endpoint clusters. A template forbids at most $8K$ actual donors: it has at most four ordinary destinations, or three and a bridge. An actual source is forbidden by at most $2(5K+4Y/W+5)+1$ templates. Their sum is below $L/2<c$, by $K\le L/(s-1)+1$, $s\ge100$, $L>2s^2$. This proves Hall and all of the required specialization cleanliness.

## 4. Joint exceptional rank and exterior incidence

Each ordinary source serves at most two owners in a given cluster, so the essential second-axis triple intersection argument is unchanged. The active ordinary label bound is now $v_i\le s(9+4Y/W)$, so
\[
 s+m+v_i+5\le 11s+4L/(s-1)+5<b/4 .
\]
Use $s\ge100$, $L>2s^2$ and $b\ge L/2$. The number of fixed labels satisfies
\[
 r-N\le (6K+4Y/W+5)s+m+3<6L .
\]
Indeed $(6(s-20)+4)/(s-1)+12s/L+3/L<6$. These bounds suffice for the same independent fixed cells and preserve the homogeneous extension of every exceptional row and column in subspace (2); its free dimension is more than $21\cdot3b/4>6L$.

For support at least $\ell=\max(3,\lceil(a-m)/(a-s-m)\rceil)$ the wide free-count annihilator calculation is unchanged. For $m\ge4$, supports smaller than $\ell$ again fit in one owner's image by $\ell-1\le m/2$. For $m=3$ and support two the same individual dimension exceeds $2L$: indeed $2s+v_i+m-1< b/4+s<L/3$ by $L>2s^2$. For $m=2$ and support two the earlier lower bound $2\kappa-P_i$ follows from $2v_i\le P_i$ at regular owners using $P_i\ge W$ and $18s\le W$. At a small owner $v_i\le6s$; the same lower bound follows when $\delta\ge6s+1$ from $\kappa=L-2s-\delta$. If $\delta\le6s$, then $J=t(t-1)+\delta\le W+8s<2W$ and NEGATIVE_BEYOND already applies, so omit that range from this argument. For $m=1$ use the established single-exception calculation, regardless of the ordinary demands.

Finally $N>mL+2aK+b$ follows from the wide free-count numerical comparison $ab/L-a(2M/Y+2/L)>2s-11$ since $r>ab-(s+1)L$, now $r-N<6L$, and $s+m+8\le2s-12$. The same other exterior estimates, dependent-stratum exclusions and genuine common open argument finish the theorem. All finite arithmetic replays are checks of the construction, not substitutes for these estimates or verification of arbitrary tensor Jacobians.

For the residue-free consequence set $m_0=s-20$ and use $m_0L/Y\ge Y/W+1$ to obtain $\lfloor m_0L/Y\rfloor W\ge Y$, hence (Z).
