# What a peeled donor can and cannot split

These elementary statements concern the proved degeneration, not generic rank by themselves. Use \(V=(A\otimes B)/\langle R_i\rangle\), and the images \(H_i\subset V\) of the pair tangents. Take a high donor consisting of a repeated block \(I\) with \(s\) labels and an exceptional label \(j\), with \(\sum_{i\in I\cup\{j\}}H_i=V\). Let \(E_j=H_j\cap\sum_{i\in I}H_i\), of dimension \(J-W\) in the adjacent case.

## Broadcast of the exceptional part

Let the first-order third factor of \(j\) move toward the vector \(\sum_\ell \gamma_\ell e_\ell\) of several receivers, and keep the first-order third factors of the repeated block zero relative to their donor. The tangent relations supported on this donor have first-order image exactly
\[
 u\longmapsto (\gamma_\ell\,\pi_\ell(u))_\ell,\qquad u\in E_j ,
\]
where \(\pi_\ell:V\to V/M_\ell\) are the quotient maps by the prepared spaces on these receivers. Indeed a relation \((h_i)\) has \(\sum h_i=0\), and its exceptional component \(h_j\) ranges over exactly \(E_j\). Thus the joint rank into the active receivers is \(\dim E_j-\dim(E_j\cap\bigcap_{\ell:\gamma_\ell\ne0}M_\ell)\). Equivalently the map is onto if and only if the maps of the annihilators \(M_\ell^\perp\to E_j^*\) are individually injective and their images are in direct sum (over the receivers with nonzero weights). The outputs are not independent merely because each receiver's test is separately onto. When ordinary crossings have already reduced the residual of every receiver to \(L-J\), the capacity condition \(\sum_\ell\dim(V/M_\ell)\le J-W\) is necessary but not sufficient for this broadcast.

## Obstruction to arbitrarily small pure-coordinate pieces

Consider the \(s\) third-factor paths of the repeated block after cancellation of the common and first-order terms. Subtract any common power-series path. Suppose each regularized ordered cross is assigned individually to a single pure coordinate receiver by the leading nonzero coefficient of a path difference, with no linear combinations of different crossed pairs at the target. Then, if one wishes to send **all** \(s(s-1)\) directed crossings, at least one receiver must receive at least \(2(s-1)\) of them.

At the first degree where the paths' coefficients are not all equal, partition labels by equality of coefficients. For any two distinct classes, their coefficient difference must lie on a coordinate line. All the distinct coefficient vectors therefore lie on the same affine coordinate line: fix one as origin; two nonzero differences in different coordinates would themselves differ in two coordinates. Consequently every cross between different classes goes at this order to the same receiver. If the nontrivial partition has sizes \(s_i\), it has \(\sum_{i<j}s_i s_j\ge s-1\) unordered cross pairs, minimized at \(1,s-1\). Both directed crossings of each pair have the same leading coordinate. This proves the assertion. The argument allows arbitrary later terms and arbitrary disjoint repeated subgroups. It does not prevent reserving/discarding some crossings, combining tangent relations, or broadcasting to a noncoordinate direction; in particular it is not an obstruction to H3 itself.
