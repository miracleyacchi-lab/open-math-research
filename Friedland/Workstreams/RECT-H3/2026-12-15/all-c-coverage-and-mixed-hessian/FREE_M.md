# Free choice of the exceptional count: no divisibility loss

In the multicast theorem retain $s\ge60$, $Y\ge W$. **It suffices to find any integer**
\[
 1\le m_0\le\lfloor s/2\rfloor,\qquad
 m_0L\bmod Y\ \le\ (\lfloor m_0L/Y\rfloor-1)W . \tag{F}
\]
In particular any exact ratio with reduced denominator at most $\lfloor s/2\rfloor$ works for $L/Y$. The previous residue-free inequality implies (F) by taking $m_0=\lfloor s/2\rfloor$. Here the exceptional count is a shared cluster count, not the Euclidean remainder of PEELED_TRANSFER.

Indeed split $v=\lceil cY/L\rceil$ into copies of $m_0$ and at most one nonzero remainder $e<m_0$. Put $h=\lfloor mL/Y\rfloor$ on each cluster of size $m$ exceptions. If $\sum h\ge c$ use the multicast cyclic case unchanged. Otherwise assign sizes $h,h+1$ summing to $c$, giving the optional remainder cluster size $h+1$ **first**. Thus every cluster at its lower size has $hW-(mL\bmod Y)\ge W$ by (F). Larger clusters require no gate. All ordinary, paired and source assignments of the multicast theorem still apply. The number of clusters is still at least $v/\lfloor s/2\rfloor>10$ and all size and exterior estimates use only the upper bound on $m$.

For the geometric step, $m=1$ uses the single-exception calculation. For every $2\le m\le\lfloor s/2\rfloor$ the subspace (2) of the multicast proof and its three-owner spanning argument apply without change. Only the two-owner lower bound needs care at small $m$. The number $v_i$ of active ordinary labels for owner $i$ is zero if $P_i=0$ and at most $s(4+P_i/W)$ otherwise, by counting interior templates on that list (at most two short, at most one rounded excess test). Thus $2v_i\le P_i$ in all cases since $P_i\ge W$ if positive and $10s\le W$. The individual rank in (2) is at least
\[
 m(L-2s-v_i-m+1)\ge2(L-2s-v_i-1)
 \ge2\kappa-P_i\ge d_i+d_j
\]
for any other owner $j$. The first inequality uses monotonicity up to $\lfloor s/2\rfloor$ by the $b/4$ estimate; the second uses $\kappa=L-2s-\delta$, $\delta\ge1$. Consequently even support of size two carries its full required rank. The same exterior incidence, simultaneous genuine columns and grid argument finish (F).

This criterion still has a one-sided approximation obstruction. For example the existence of a nearby rational on the wrong side alone is not a proof of (F).
