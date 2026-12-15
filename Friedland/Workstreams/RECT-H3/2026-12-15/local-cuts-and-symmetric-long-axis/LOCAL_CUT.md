# Local Grassmann cut for radial compression

Retain notation, derivative identity (2) and the rank threshold \(K\) of the relation-rank note. This improvement allows the cutting plane to meet only the **selected** contact spaces. Its existence for arbitrary arrangements is proved below, and no irreducibility, equivariance or smoothness of the family of solutions of the cutting problem is needed.

Write \(B_i^{(1)}\subset B_i\) for pure first-factor velocities; \(\dim B_i^{(1)}=M-n_2\). Consider integers \(1\le v\le H,\ t=\lfloor vy/s_*\rfloor+1,\ t\le r\), satisfying
\[
     t\max(0,H-M-v+1)\le v(H-v),\qquad
     t\le\min(a,b-n_2,a-M+n_2),                                  \tag{4}
\]
or the second condition with the axes exchanged (so use \(t\le\min(a,b,a-n_1,b-M+n_1)\)). Set \(e_0=t-v,\ R_0=N-f(t)+1\). Necessarily \(R_0\le r\) and there is some integer \(1\le e\le\min(e_0,y)\) with
\[
                 e(N-e)+(e-1)R_0\ \ge\ 2K R_0.                   \tag{5}
\]
Thus one can test cut dimensions much smaller than \(H-M+1\). The hypotheses involve only the actual subspaces of a potential obstruction. In particular \(t\le a,\ M\le b-t\), together with an upper bound \(M-n_2\le a-t\) on the pure first part, suffice for the second gate. There is **no** hypothesis that the \(B_i\) are generic subspaces of \(S\).

**Grassmann cut.** For any \(t\) subspaces of dimension \(M\) in a vector space \(S\) of dimension \(H\), the first condition in (4) guarantees a \(v\)-plane meeting each nontrivially. This is automatic if \(v+M>H\). Otherwise write \(S=V\oplus Q\) with \(\dim V=v\) and put \(D=H-M-v+1>0\). Choose \(t\) full-spark lines \(\ell_i\subset V\) and coordinate \((M-1)\)-planes \(C_i\subset Q\), omitting \(D\) coordinates per plane. Cycle the omissions consecutively through the \(H-v\) coordinates: no coordinate is omitted more than \(v\) times because \(tD\le v(H-v)\). At \(B_i^0=\ell_i\oplus C_i\) the intersections with \(V\) are simple lines. On the open stratum of line intersections, the equations for nonzero intersection are locally \(D\) equations per label: pass to the matrix of \(V\to S/B_i^0\) with rank \(v-1\), and eliminate the invertible \((v-1)\)-minor. The derivative with respect to the moving \(v\)-plane alone is the map
\[
  \operatorname{Hom}(V,Q)\ \longrightarrow\
        \bigoplus_i\operatorname{Hom}(\ell_i,Q/C_i)
\]
given by restriction followed by projection. It is onto because in each coordinate at most \(v\) line evaluations are required and these are independent. The implicit function theorem thus supplies solutions for a Euclidean open set of \(t\)-tuples of \(M\)-planes. Since the incidence of nonzero intersections is closed and projection from a product with the projective Grassmannian is closed, its image contains the Zariski closure of that open, which is the entire irreducible product. This proves the claim for every arrangement.

**Uniformity of the lift independence.** For the first orientation of (4), project an ambient relation of selected tangent lifts modulo the selected second factors. Independence of the selected first marks and generic disjointness of the second projections of the original \(B_i\)'s from the other selected second factors force every second velocity zero. The remaining velocities are in \(B_i^{(1)}\), so projecting modulo the selected first factors kills them by the pure-first disjointness and the independence of the selected second marks. Both disjointness assertions follow by taking a basis of the other factors modulo the own line and using permutation equivariance of the **original** spaces, before the cutting plane was chosen. This proves that the lifts of all selected \(B_i\)'s are independent modulo selected radials, also for every subset. Transpose for the other orientation.

**Compression.** Pick lines \(\mathbb C\beta_i\subset V\cap B_i\) at the selected labels. Take the shortest prefix of size \(t'\) whose line span of dimension \(v'\) has \(t's_*>v'y\); such a prefix exists by construction. Then \((t'-1)s_*\le v'y\), whence
\[
               t'-v'\le\lfloor v'w/s_*\rfloor+1\le e_0 .
\]
Choose a nonzero relation \(\sum_{i\le t'}G_i\otimes\beta_i=0\), \(G_i\in Z_i\), by dimension. Its coefficient span has dimension \(1\le e\le t'-v'\) by scalar nullity. Write \(I\) for the indices with nonzero coefficients, \(d=|I|\le t\). Apply derivative lifting (2) using **only** \(I\). This works even for special cut solutions because that argument extends a tensor relation in the full kernel for the fixed index set, not inside the auxiliary Grassmann incidence.

Some outside radial coefficient is nonzero by uniform lift independence. Project the expansion into the quotient by the selected affine tangents at \(I\); this is the \((a-d)\times(b-d)\) product quotient. Any \((a-d)(b-d)\) of the outside radial images are independent if that many exist, and when fewer exist they are independent. This is the generic pair property simultaneously for all index sets \(I\), not an independence assumption on coefficients. Consequently at least \((a-d)(b-d)+1\) outside coefficients must be nonzero. The coefficient span meets \(K_i\) at every label in \(I\) and at all such outside labels, hence at least
\[
       d+(a-d)(b-d)+1=N-f(d)+1\ge N-f(t)+1=R_0
\]
labels in total, since \(f\) increases up to \(a\) for \(a\le b\) (weakly at the final step for \(a=b\)). This proves \(R_0\le r\). Apply the covering-space incidence count for (3) of the relation-rank note to those \(R_0\) labels. There are only finitely many possible subsets and they are all generic. The rank cutoff \(K\) still uses **all** \(r\) marks since the whole covering space lies in \(W\). This proves (5).

These tests are necessary for any defect, not a proof ruling out all residual formats.
