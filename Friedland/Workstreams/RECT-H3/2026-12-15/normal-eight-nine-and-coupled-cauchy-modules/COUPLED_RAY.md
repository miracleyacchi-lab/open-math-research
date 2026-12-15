# Coupled Cauchy modules give an unbounded noncontained family

**M+C.** For every integer \(n\ge3\), set
\[
(a,b,c)=(5,\ 9n-3,\ \lfloor(34n-15)\,9/11\rfloor).
\]
These are strict H3 formats, with \(r=34n-15,\ E=11n,\ L=9n,\ d=2n\),
and their actual critical tangent maps are onto. This realizes
unbounded \(d\) far outside the preceding sum-of-axes sufficient gate.
It is not an extrapolation from testing the tensor dimensions of this
ray. One fixed exact matrix is reused in a symbolic construction.

Indeed \(c=\lfloor NL/E-L\rfloor\) since \(r=N-E\). The width of the
admissible interval for \(c\) is \(NL/[E(E+1)]=(405n-135)/(121n+11)>1\),
so the floor gives the prescribed \(E\). The inequalities
\(b<c<(a-1)(b-1)\) follow by substitution, and \(c>E\) for \(n\ge3\).
Thus any hypothetical obstruction would have strictly deficient
third support \(p<c\) (because \(p\le E\)).

## Actual enlarged normals of the two-row block

Use the pinned December 4 multiple-cut graph construction, with its
\(u=\min(a-3,b-d-1)=2\), \(H=d+u=2n+2\), \(f=H+1=2n+3\) and
\(A_0=a-3-u=0\). Here the actual common normal ambient space is
\(V=F\oplus B^*\), of dimension \(f+b=11n\), with \(F\subset B^*\)
containing the all-ones functional. The enlarged normal \(T_i\)
at a distinguished label \(i\) consists of
\(R\in F\) with \(R(y_i)=0\), and \(Q(y_j)=K_{ij}R(y_j)\) for \(j\ne i\),
\(Q(y_i)=0\), where \(K_{ij}=(w_j-w_i)/(v_i-v_j)\).
The actual \(K_i\) may independently be chosen as codimension-two
subspaces of these \(T_i\) by the two real graph cuts in that proof.

Separate the \(b\) second-factor coordinates into \(n-3\) modules
of nine coordinates, and nine further modules: six of size three
and three of size two. Their counts sum to \(9(n-3)+24=b\).
In each nine-coordinate module take two functions with values
\(T\) and \(1-T\) supported on its own coordinates, using the
explicit vector \(T\) of the replay; the two are independent.
In each smaller module take one indicator function.
This defines \(F\) of dimension \(2(n-3)+9=f\) containing the
all-ones functional. Take 11 selected labels among the smaller
modules, at most two per module. Their \(v_i\) and \(w_i\) and their
two-row coefficient columns \(G_i\) are polynomial/rational
parameters, with all \(v\)'s distinct.

## Rank tests on every subset of the 11 labels

For any subset of size \(z\), consider its enlarged sum
\(\sum_i G_i\otimes T_i\subset V^2\). It splits over the modules
because the \(R\)-space is a direct sum of the stated supported
functions and each condition \(R(y_i)=0\) is local to one module.

In every nine-coordinate module all 11 selected labels are
outside it. The \(22\times22\) matrix of their two local columns
each has nonzero determinant: the replay lists all parameters
for this local witness and verifies rank 22 modulo 1009.
Differences of distinct nodes used in the denominators are
units at that prime. Thus the local square determinant over
characteristic zero is not identically zero. Independence
for any of its \(2z\) columns follows. The enlarged local
space is the \(2(2+9)\)-dimensional target; the two R coordinates
are the coefficients in the chosen two-function basis,
not arbitrary new tensor rows. When there are many modules,
each determinant is a separate nonempty open of the same
irreducible parameter space, even with all nodes required
distinct. One may witness each open separately; no claim
that identical nodes can be used at all modules simultaneously.

For a smaller module with \(j\) coordinates, put \(q\) equal to
the number of selected labels of the subset lying inside it.
Its projected rank is generically at least
\(\min(z-q,2(j+1))\). To see this, only outside labels contribute
its indicator direction; choose \(w_i=0\) on outside labels and
\(w_k=1\) on that module. The scalar columns are
\((1,(v_i-v_k)^{-1}_k)\). Up to \(j\) columns are independent
by a Cauchy minor. For \(j+1\) columns take one \(v_i\) to infinity,
retaining its constant component and a Cauchy minor on the others.
For two Gale rows split selected columns between coordinate
vectors for \(G_i\), separately using such independent sets of
size at most \(j+1\). This proves the rank open for the module
and subset. Different auxiliary values to witness different
module/subset opens are legitimate: their finite product is
nonzero on the common irreducible configuration chart.

For \(z\le9\) the sum of the ranks of the smaller modules is at
least \(6\min(z,8)+3\min(z,6)-z\), since the total \(q\) is \(z\).
This is at least \(6z\). For \(z=10,11\) each \(q\le2\), so
all 66 target dimensions of the smaller modules contribute,
again at least \(6z\). Thus every subset has total enlarged
sum dimension at least \(2(n-3)z+6z=2nz=dz\).

Apply the linear Hall--Rado lemma of the pinned multiple-cut
proof to \(d\) copies of each space \(G_i\otimes T_i\). The subset
rank tests just proved give \(d\) independent actual directions
per label, with their total independent. Choose the corresponding
\(d\)-plane \(K_i\) by the two allowed cuts. The parameter opens
intersect the spectral opens in the actual-pair realization.
There is therefore a genuine injective two-row Gale block
on 11 labels, with \(11d=2E\); any restriction to fewer labels
stays injective.

## Critical assembly and integer grid

A single row carries any five chosen labels by the proved full
normal-sum theorem (indeed \(5d\le E\)). Use disjoint two-row
blocks and one single row if necessary. Their capacity is
\(\lfloor 11(r-c)/2\rfloor\ge r\), which is exactly the
integer consequence of \(rd\le(r-c)E\). All actual nonzero
minors are opens of the same pair space, so the simultaneous
assembly is valid, allowing smaller blocks by restriction.
The recovered tangent map is onto by the usual Gale correspondence;
apply the full actual maximal-minor interpolation for the grid.

For comparison, the earlier balanced-block sufficient criterion
alone does not give these formats for large \(n\). In a block
of \(k\) rows attempting \(5k+j\) labels, \(j>0\), the dimension
bound requires \(j<k\), and its balanced condition requires
\(j\le10k/(n+10)\) since \(5H=10n+10<E\) at \(n>10\) and
\(6H>E\). Summed across all blocks this allows at most
\(5(r-c)+10(r-c)/(n+10)\) labels, whereas
\(r-5(r-c)= (34/11)n+O(1)\) is unbounded.
This compares that particular sufficient construction, not
every other manuscript or the full conjecture.
