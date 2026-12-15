# Exact small-set independence in the contact flag

**M.** Use the strict long-third generic-defect setting and notation of [CONTACT_FLAG.md](https://github.com/miracleyacchi-lab/open-math-research/blob/d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69/Friedland/Workstreams/RECT-H3/2026-12-16/affine-fiber-and-split-global-ranks/CONTACT_FLAG.md). At the same commit use
[the moving-subspace correction](https://github.com/miracleyacchi-lab/open-math-research/blob/d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69/Friedland/Workstreams/RECT-H3/2026-12-15/first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md).
Here \(A=a-1,\ B=b-1,\ K=\lceil E/B\rceil\le a,\ n_1=\dim\pi_1J_i,\ n_2=\dim\pi_2J_i,\ m=\dim J_i\). Put \(p_Z=E-H,\ g=p_Z-w,\ Z=(\sum J_i)^\perp\). The proof works for both support types. All spaces arise on the symmetric smooth generic incidence open. No independence of the unknown \(J_i\) as sampled Grassmannian points is postulated.

## 1. No outside correction for a short scalar relation

Take any \(k\)-set \(I\) with \(1\le k<K\), and suppose \(V_I=\bigcap_{i\in I}(Z\cap K_i)\ne0\). If \(u_i\in J_i\) satisfy a scalar projected relation \(\sum_{i\in I}[dR_i(u_i)]=0\), write its unique ambient lift
\[
       \sum_{i\in I} dR_i(u_i)=\sum_{\ell=1}^r\lambda_\ell R_\ell.
\]
For every \(G\in V_I\), tensor this equation by \(G\). The moving-subspace correction forces \(\lambda_\ell G\in Z\cap K_\ell\) at every outside label \(\ell\notin I\); it requires no extension of the relation. Its hypotheses hold since \(J_i\subset B_i(Z)\) and \(V_I\subset Z\cap K_i\).

If an outside coefficient can be nonzero, then for **each** outside label some relation has a nonzero coefficient there. To see this, the kernel of the projected sum and its coordinate maps to outside radial coefficients have constant generic ranks (orders of minors). The outside maps do not depend on the choices of lifts, which change only the selected coefficients. All those ranks agree by permutations fixing \(I\) on the irreducible generic bundle; intersect the finitely many rank opens. Thus the whole \(V_I\) would lie in every outside \(K_\ell\). The outside first marks span the entire first factor since \(r-k\ge a\) (use \(r>ab/2,\ k<a,\ b\ge4\)). A form separately killing all these first marks vanishes. This contradicts \(V_I\ne0\), proving that only selected radials enter the lift.

## 2. Exact independence from either velocity projection

Write \(D_k=\dim\sum_{i\in I}J_i\). Now \(k\le a\le b\), so the selected first marks and selected second marks are each independent. Projecting the ambient relation to the second-space quotient by the selected second marks shows that every second velocity belongs, modulo its own mark, to the span of the other selected second marks. Similarly for first velocities.

For fixed \(i\), the images of all the other second marks in the quotient by \(y_i\) and \(\pi_2J_i\) span dimension \(B-n_2\), since already the raw other second marks span the ambient second space. At a generic point the rank of the images of any given subset depends only on its size: use the simultaneous rank opens for all subsets and permutations fixing \(i\). Since a basis can be selected from the whole list, every subset of size \(k-1\) has rank \(\min(k-1,B-n_2)\) there. Thus the allowed second velocity at \(i\) in a relation belongs to a space of dimension \((n_2+k-1-B)_+\). The analogous first-axis bound is \((n_1+k-1-A)_+\).

The map from the space of relations to the list of second velocities is injective: if all vanish, independent selected second marks in the ambient equation force each first velocity to be radial, hence projectively zero. Interchange axes for the other injection. Therefore, **whenever \(V_I\ne0\)**,
\[
 D_k\ge k(m-\delta_k),\qquad
 \delta_k=\min\{(n_1+k-1-A)_+,\;(n_2+k-1-B)_+\}.
\]
In particular \(D_k=km\) if \(m\le B-k+1\), or if \(n_1\le A-k+1\), or if \(n_2\le B-k+1\).

## 3. Improved necessary inequalities

For \(K\ge2\) put \(\delta=\delta_{K-1}\); for \(K=1\) put \(\delta=0\). In the contact-flag proof the weight of \(D_{k-1}\) is \(\Delta_k-\Delta_{k+1}\). A positive weight entails \(\Delta_k>0\), hence the needed \(V_{k-1}\ne0\). Thus the bound of §2 applies to every term that matters, also when intersections vanish early. The same telescope gives
\[
                g(m-\delta)\le rm-\nu-\sigma-(c-w)H.
\]
If \(\delta=0\), in particular for \(m\le B-K+2\), this removes the entire first-projection loss. Writing \(Q=E/L,\ m+w+j=L,\ cE=rL-\sigma\), this is equivalently
\[
 \begin{aligned}
 (c-L+j)(H-Qm)&\le wm-Qjm-\nu-\sigma(1-m/L),\\
 (c-L+j)p_Z&\ge (r-E-m)w+rj+\nu.
 \end{aligned}
\]
For general \(\delta\), add \(g\delta\) to the first right-hand side and subtract it from the second. These are genuine incidence obstructions, not an unconditional exclusion of every long-third format. In particular when \(c-L\) is small one cannot drop \(wm\) or silently replace \(H\) by \(Qm\).
