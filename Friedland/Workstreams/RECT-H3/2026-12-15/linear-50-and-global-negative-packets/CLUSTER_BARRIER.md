# A necessary budget gate for disjoint exception clusters at a perfect format

This is a limitation of a specified degeneration, not a tensor-rank counterexample. Let $Y=E-sL>0$, $W=s(s-1)$, $\kappa=Y+W$, and suppose $rL=cE$ (perfect expected rank). Put $s$ actual owner labels on every third-axis slice; there are $v=r-sc=cY/L$ exceptional labels. Take any fixed disjoint partition of owner slices into clusters, using $k_j$ owners and $m_j$ exceptional labels in cluster $j$, with every exceptional third vector supported entirely on its cluster. Permit arbitrary scalar tests formed using the ordinary crossed relations, including shared tests coupling different clusters, but at most the $\sum_i W=cW$ independent ordinary relations supplied by the owner groups. Count all exceptional arms, not just particular selected lifts.

After radial and zeroth order owner arms are factored out, the residual dimension is $c\kappa$. Every exceptional label supplies at most $L$ additional first-two-axis arms: they meet in the radial direction, and after factoring the radial each factor loses one dimension. All exception columns from cluster $j$ live in its $k_j$ residual slices of total dimension $k_j\kappa$, so their total rank is at most $\min(m_jL,k_j\kappa)$. By subadditivity the entire span has rank at most
\[
 cW+\sum_j\min(m_jL,k_j\kappa)
 \le cW+vL=c\kappa.
\]
Thus a successful construction must have $k_j\kappa\ge m_jL$ at **every** exception cluster. This argument gives no sufficiency claim when the count is met, and does not constrain degenerations in which exception labels cross cluster boundaries or additional relation kernels are mixed.

Fix a bound $M$ on the number of exceptions in each cluster. If every integer $1\le m\le M$ fails the zero-demand gate
\[
 mL\bmod Y\le\lfloor mL/Y\rfloor W,
\]
then for $h=\lfloor mL/Y\rfloor$ we have $h\kappa<mL$, so every cluster carrying $m$ exceptions must have $k\ge h+1>mL/Y$. Summing over the exception-carrying clusters yields $\sum k_j>vL/Y=c$, impossible even before allocating empty or inactive clusters. Therefore some admissible $m$ for the gate is **necessary** for every such bounded-cluster degeneration, not only the specific allocations used so far.

In the perfect family $s=100,Q=211,p=130,L=211n,Y=130n$ from the residual note, for all $n\ge10^7$ the necessary gate fails for $1\le m\le80$ by direct coprimality and $hW<n$. More generally at fixed coprime $Q,p$ and arbitrary fixed $M<p$, the same argument works for all sufficiently large scaling $n$. This rigorously singles out the obstruction that a nonclustered route or a much larger exception span must overcome.
