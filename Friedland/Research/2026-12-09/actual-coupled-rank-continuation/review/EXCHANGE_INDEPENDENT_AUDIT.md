# Independent audit of the residual-line exchange proof

2026-12-09 JST. Audited file: [exchange/PROOF.md](../exchange/PROOF.md).
The review below concerns the stated residual-line support class. It does
not certify the full Friedland conjecture.

## 1. Findings

No mathematical defect was found in Theorems 1--2 or their stated
corollary. The actual rank-one probes, the independent-representative
step, and the use of symmetry on the full parameter space are consistent.
The unproved inequality rho >= ceil(p/k) is explicitly retained.

The following details were checked independently.

### The actual three-cell construction

Put u=a-t and v=b-t. The local conormal before external arms has

\[
D_0=2uv+t(u+v)
\]

scalar dimensions. The condition D_0-2E=1 forces t and a+b odd;
therefore t>=3 and u,v have opposite parity. After the distinguished
radial arm and the ordinary probes, exactly the three reserved cells
(1,*), (2,*), (3,*) remain. The ordinary probes kill
2(uv-1)+t(u+v)-3=D_0-5 dimensions, in (D_0-5)/2 pairs.

The pairings have no hidden interaction with the reserved column:

- A within-column row-strip pairing uses only the chosen two cells.
- A cross pairing of two leftovers in different unmarked columns has
  distinct own indices; its two unwanted cross cells were already
  killed within their columns. These columns exclude the reserved one.
- The transposed statement handles the column strip.
- When both leftover lists have odd length, the final row-strip and
  column-strip leftovers have distinct own indices. The two unwanted
  cross cells lie in the zero marked square and the killed free core.

Thus the last probe restricts exactly to
(c_1,c_2,c_3) -> c_1 w_1+c_2 w_2+c_3 w_3. Its kernel is a line and
each kernel coordinate is nonzero because each pair of w_i is
independent. The A-gradient on that line has rank two. All external
arms used are actual rank-one probes and their total number is E.

Transposition provides a witness for the other projection. The
construction uses t<a and t<b; the ordering a<=b is not used in the
pairing argument, so transposition introduces no additional hypothesis.
These two witnesses need not coincide. On the same irreducible actual
factor space, constant-kernel-rank and rank-two-gradient conditions
are nonempty Zariski opens, and their intersection is nonempty. This
establishes the simultaneous assertion of Theorem 1.

### The simultaneous mixed-map formula

For fixed actual factors in the simultaneous one-dimensional-kernel
open, the source column for block i can be any vector in

\[
S_i=\bigoplus_{j=1}^k S_{ij}.
\]

This is an actual parameter statement: the components x_ij of all
mixed first vectors are independent, and none enters the retained
local conormal equations. Consequently the independent-representative
formula gives exactly

\[
\max_x\operatorname{rank}\Phi
=\min_I\left(p-|I|+\sum_j\dim\sum_{i\in I}S_{ij}\right).
\]

On the full factor parameter space, the two stated permutation actions
preserve the systems. Intersecting finitely many maximal-rank opens
justifies a common generic function f(|I|), independent of the
receiver. Applying submodularity to two m-subsets with intersection
size m-1 gives concavity of f. The concave integer sequence kf(m)-m
attains its minimum at an endpoint, giving

\[
\operatorname{rank}_{\rm gen}\Phi=\min(p,k\rho),\qquad
\operatorname{corank}_{\rm gen}J=[p-k\rho]_+.
\]

This does not assert symmetry of subspace ranks on a fixed special
factor tuple. The pointwise formula above is the correct statement on
such a tuple when its local kernels are lines.

Finally, Theorem 1 gives rho>=2 and hence the stated corank bound
[p-2k]_+. The conversion from filling to critical generic-rank equality
is made only when the number r of labels is the critical expected
rank. No classification of all formats follows from this condition.

## 2. Extension of the exact rational-map interpretation to k mixed labels

This section verifies the additional interpretation suggested during
the audit. It is a reformulation, not a new lower bound for rho.

Fix sufficiently general pure factors. Let

\[
X=\mathbb P(A)\times\mathbb P(B),\qquad Z=X^k.
\]

For block i, let G_i be the local conormal imposing only the pure
labels: its own full tangents and all other pure first arms. Equation
(7) of the audited proof and the retained exact pair formula give

\[
\dim G_i
=2ab-t(a+b)-2(p-1)t=2k+1.
\]

At z=(y_j,z_j)_(j=1)^k, stack the k actual first-arm evaluations:

\[
E_i(z):G_i\longrightarrow
\bigoplus_{j=1}^k P_i^*\otimes\mathcal O_X(1,1)|_{(y_j,z_j)},
\quad F\longmapsto(F(-,y_j,z_j))_j.
\]

In local trivializations E_i is a 2k-by-(2k+1) matrix of the actual
evaluation functions. It has generic rank 2k, because its kernel is
the retained residual line K_i. It defines

\[
\Psi_i:Z\dashrightarrow\mathbb P(G_i)\simeq\mathbb P^{2k},
\qquad z\mapsto[\ker E_i(z)],
\quad \Psi=(\Psi_i)_i.
\]

For a local generator F_i of K_i, differentiating E_i F_i=0 gives
E_i dF_i=-(dE_i)F_i. The induced map
G_i/K_i -> direct-sum_j P_i^* is an isomorphism. Thus dPsi_i, after
an invertible change of target, is

\[
(\dot y_j,\dot z_j)_j\longmapsto
\left[u\mapsto F_i(u,\dot y_j,z_j)
                   +F_i(u,y_j,\dot z_j)\right]_j.
\]

Its cotangent image is the actual direct sum
direct-sum_j S_ij inside T_z^*Z=direct-sum_j T_(y_j,z_j)^*X.
After stacking over i and reordering by receiver j, the differential
has no off-receiver blocks. Hence, at any point of the constant-rank
open,

\[
\operatorname{rank}d\Psi
=\sum_{j=1}^k\dim\sum_i S_{ij}.
\]

In characteristic zero, generic differential rank equals image
dimension. For sufficiently general fixed pure factors the generic
receiver ranks are all rho, and therefore

\[
\boxed{\dim\overline{\Psi(Z)}=k\rho.}
\]

Theorem 1 also implies that each individual Psi_i has differential
rank 2k and is dominant onto its own P^{2k}. Dominance of each
projection does not prove a lower bound of p for the joint image.
The exact completion criterion becomes

\[
\boxed{\dim\overline{\Psi(Z)}\ge p,}
\]

equivalently rho>=ceil(p/k), with precisely the same unproved
aggregate-rank issue as before. This k-label extension agrees with
the [one-label actual-map note](ACTUAL_GRADIENT_MAP_AND_SOURCE_SCOPE.md).

## 3. Certification boundary

This is a symbolic independent audit. It does not certify unprovided
numerical controls or add an all-literature claim. Its conclusions are
the validity of the stated conditional support theorem and the exact
map interpretation above. The all-format completion remains open in
this research package.
