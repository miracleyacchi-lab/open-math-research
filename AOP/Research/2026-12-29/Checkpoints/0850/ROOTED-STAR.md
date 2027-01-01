# All admissible source counts without divisor/prime restrictions: rooted-star mark routing

Status: proposed short strengthening of the sibling many-source positive-shift theorem. No new inequality assumptions or changes in its rank arithmetic/cluster/slot/test proofs. Removes a combinatorial restriction on the old D-motion label assignment, with no external graph-decomposition theorem required.

## Statement

In the sibling many-source result for d=p=a−1≥3 and Δ≥p, instead of restricting number g of actual source cells by \(2\le g\le p-D_{\rm div}\), allow EVERY
\[
 2\le g\le p-1.
\]
The exact same arithmetic \(m=\lfloor(p\Delta-1)/a\rfloor\), \(E=p\Delta-am\), \(q=\lceil(m+1)/g\rceil+1\), critical \(bE>mC\) and width/shift gates apply. Thus in particular choose g=p−1 even when p composite. All true lower and upper rank conclusions of the sibling theorem under its gates are retained. Only the ordinary assigned mark mapping changes.

## Proof

Choose an actual non-source cell s0 (exists g≤p−1), label the p−1 ordinary assigned marks by distinct cell labels \(v_r\) enumerating ALL D cells except s0. Mark p remains stationary then receives its small unassigned η rates; stars still explicitly at source cells. For every actual source u, assign mark r to receiver
\[
 e(u,r)=
 \begin{cases}
 v_r,&v_r\ne u,\\
 s0,&v_r=u.
 \end{cases}
\]
For a fixed u this is a bijection from the p−1 assigned marks to all p−1 cells other than u, so every edge of its true old full-other-cell D graph is used exactly once, precisely the assignment required by the old independent degree-two relay and all assigned ordinary-star formulas. Non-source ordinary rates remain as before. No need for receiver assignments at different source cells to be cyclic or related beyond the common-mark labels used for physical C differences.

Fix a single assigned mark r. Its physical source difference constraints graph has exactly the directed edges \(u\to e(u,r)\) for source u. If v_r not a source, these are all stars pointing into v_r (each source distinct, no loop). If v_r a source, every other source points to v_r, and v_r itself points to s0. This is a tree of depth at most two on its vertices, with any other non-sources isolated. In either case the underlying graph is incapable of cycles. Consequently arbitrary quotient vector values \(h^u_{i,r}-h^{e(u,r)}_{i,r}\) can be simultaneously realized by solving potentials from the root of that forest; if the actual reference cell (old baseline) is not its root, subtract one common vector on that component to set reference potential zero without changing differences. This is exactly the forest property needed by the sibling H-difference proof. In fact no permutations/diagonal mark cover or Hamiltonian decompositions of the complete graph are needed.

The rest of the sibling proof is invariant under the chosen bijections: at receiver e there is one assigned mark per other source u, its own group star B count unmodified, each assigned relation derivative uses that source's rate and projected actual C difference, unassigned mark p motion unaffected, and residual slot allocation, common C source difference compatibility, H form dimension, star-target relation functions for the now assigned mark, and selected unused-receiver constant tests unchanged. The old physical common E_i+E_pred quotient uses *all* other-cell differences, independent of how one sender labels its edges. Lower independent and upper full-rank counts unchanged. Thus the improved source count follows purely by this actual rooted-star assignment.

Auxiliary replay uses the prior generalized many-source exact coefficient code with only these per-mark receiver maps changed (sink p−1, source cells 0,…,g−1); composite p=4,6 source counts p−1 are included. H graphs generated from fixed slot inputs, their hashes recorded. No numeric extrapolation is used.

