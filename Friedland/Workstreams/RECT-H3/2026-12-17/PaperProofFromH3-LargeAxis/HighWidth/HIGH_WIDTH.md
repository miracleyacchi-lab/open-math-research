# FORTYEIGHT width exit for \(20\le s\le31\)

**Scope and conclusion.** Take the strict ordinary H3 domain over
\(\mathbb C\), with \(48\le a\le64,\ c>L=a+b-2,\ r=\lceil abc/(L+c)\rceil\),
\(E=ab-r,\ \sigma=rL-cE\). Write \(s=\lfloor E/L\rfloor\),
\(Y=E-sL\), \(W=s(s-1)\), \(\kappa=W+Y\) and
\(f(t)=t(L-t+1)\). Assume \(20\le s\le31,\ 2s+1\le a\) and the
negative layer \(0<Y<L-s(s+1)\). If \(Y<W\), or if \(Y\ge W\) and
\[
              Y^2+2WY\le(s-9)LW,                          \tag{1}
\]
then the actual addition Jacobian at \(r\) actual triples has full
rank. This is the high-layer width exit of FORTYEIGHT §1, not all
of FORTYEIGHT. The pinned PROJECTIVE_COVER width packet at
6c6971e supplies the same literal columns, normalization and exterior
kernel argument; the changed higher-support argument and scalar
estimates are given below. No new Lean or GitHub work.

## 1. Fixed scalar and allocation inputs

The packet has \(W\) ordinary **directed** crosses. We use the
NEGATIVE_BEYOND two-piece packet, ordinary allocation and clean
matching described in ALLOCATIONS.md. For the multi-owner cases
all labels are actual: \(s\) owner points on each of the \(c\)
third-coordinate slices, and \(v=\lceil cY/L\rceil\) additional points
used for exceptions. This fits because
\[
                 r-sc=(cY+\sigma)/L\ge v.
\]
All unused labels still contribute their radial arms. Put
\(\delta=f(s+1)-E=L-s(s+1)-Y\ge1\). Each owner receives \(P_i\)
directed tests with residual \(d_i=\kappa-P_i\ge0\); a cluster of
\(m\) active exceptions has \(\sum_i d_i\le mL\). Inactive
singletons have \(d_i=0\).

Here are direct checks of the geometry bounds in this range. They
do not depend on running the original interval comparison script.

**Short low residual: \(Y<W,L\le2\kappa\).**
The short private-donor allocation has \(q=1\) and at most one
private donor per target. The 12-template bound for \(s\ge8\) in
FORTYEIGHT §1.1 and the independently checked short allocation in
6c6971e apply purely to these container lengths, without the
PROJECTIVE_COVER aspect conditions. After eliminating the target,
at most \(12s+3\) distinct second vectors are needed without its
private donor and at most \(7s+4\) with one. Instead of the original
rectangle packing test use
\[
 b-s\ge s^2-61\ge12s+3,\qquad a-s\ge s+1,
\]
from \(L>s(s+1)+Y,\ a\le64,\ s\ge20\). Thus all second vectors
can be independent, while first vectors need only be independent
within each individual group (at most \(s+1\)).
The exterior count obeys \(r-N\le14s+4\le7a-3\), so
\(N>ab/2-7a+3>\max(4a-6,2b+4)\) since \(b\ge359\), \(a\ge48\).
These are exactly the inputs of the one-private-donor argument
in 6c6971e WIDTH_GEOMETRY §2: the normalized \(F\)-space has
dimension \(N+\delta\), the fibre of its genuine lift has dimension
at most \(N-\delta\), and exterior evaluations either cost two at
each label or force prohibited proportionality by the rank-four
quadratic test. Without a donor the space has dimension \(N\) and
the scalar exterior tests suffice. No additional private-lift
incidence is needed.

**Long low residual: \(Y<W,L>2\kappa\).**
Take the one-exception allocation (with inactive singletons in
the small-\(Y\) regime) and \(K=L/15+1\).
We have \(L\ge2W+3\ge763\), \(b/L>9/10\), \(K/L<7/100\),
and by the actual source lists
\[
 (r-N)/L\le(2K+5)s/L+4/L
 \le2s/15+(7s+4)/763<3s/20.
\]
Thus \(r>ab-(s+1)L\) gives
\[
 (N-2aK)/L>(19/25)a-(s+1)-3s/20
                  \ge(37/100)s-6/25>2.
\]
Also \(f(2s)-E>sL-(5s^2-3s)>(s-3)L>L+K+2\).
The source Hall bound \(8K+11<c\) follows from \(L\ge763\)
and \(c>L\). Since \(b\ge L-62>6s+6\), all projected second
groups, each with at most \(5s\) ordinary vectors plus the own,
exceptional and special vectors, fit. Here \(a-s-1\ge s\).
Consequently the one-exception two-owner argument (§3 below)
applies, with \(N>L+2aK+b\) as \(b<L\), hence \(N>4a\).
Inactive owners are handled by \(d_i=0\) as in §4.

**Large residual: \(Y\ge W\).**
Take \(M=s-9,\ K=ML/Y+1\), and use the FREE_M budget with
\(1\le m\le M\) exceptions on each active cluster. Equation (1)
gives \(ML/Y\ge Y/W+2\), so the residue gate holds for the lower
sizes; the optional smaller group is given its upper size first.
The number of clusters is \(\ge v/M>Y/M>10\).
Let \(v_i\) be the number of labels in the \(i\)-th owner's ordinary
source groups. The ordinary list bound, using at most two short
templates per cluster, is
\[
 v_i\le s(2+(P_i+5)/W)\le 3s+(Y+5)/(s-1)
       <2s+L/(s-1).                                      \tag{2}
\]
For \(P_i=0\) use \(v_i=0\). For \(P_i\ge W\),
\[
 P_i-2s(2+(P_i+5)/W)\ge W-6s-10s/W>0,
\]
so \(2v_i\le P_i\) in all cases. As \(L>2s^2\) and \(a\le64\),
we have \(b/L>9/10\) and \(K/L<1/19+1/800\). It follows
directly that
\[
 \begin{gathered}
 8K+2Y/W+9<L<c,\qquad
 3(s+\max_i v_i)+M<b,\qquad
 2s+v_i+M-1<L/2,\\
 b-s-M-v_i-5>(7/10)L,\qquad a-s-m\ge10,\\
 r-N\le(2K+Y/W+4)s+m+3 < (9/4)L.
 \end{gathered}                                          \tag{3}
\]
For example the second and third ratios on the first line
are \(<10s/L+3/(s-1)\) and \(<5s/L+1/(s-1)\); the
last ratio is \(<(2s-17)/(s-1)+7s/L<9/4\).
The second line gives the key homogeneous space bound
\[
      (a-s-m)(b-s-m-v_i-5)>r-N,
\]
after fixing all exception, ordinary and special columns and rows.

For the exterior count define \(u=s-9=M\). Since
\(K/L\le u/W+1/L\),
\[
 a(b/L-2K/L)\ge a(1-a/L-2u/W)
   > a(1-a/(2s^2)-2u/W)>2s-33/8.
\]
Indeed the middle polynomial increases for \(2s+1\le a\le64\)
because \(1-a/s^2-2u/W>0\), and at \(a=2s+1\) its two
subtracted terms are \(<(17/8)\) and \(<3\).
The latter is \(3s(s-1)-2(2s+1)(s-9)=-s^2+31s+18>0\)
precisely in the stated high-layer range. Thus the unused
\(5/8\) margin in
\[
 (N-mL-2aK-b)/L>
 (2s-33/8)-(s+1)-9/4-(s-9)-1=5/8
\]
is available for all the exterior incidence counts. In particular
\(N>4a\) since \(K>2\). Finally
\[
 f(2s)-E>(s-1)L-3W>(s-5/2)L>mL+K+2.
\]
This proves all the scalar hypotheses consumed below,
including condition (3) with \(m\) the actual exception count,
not necessarily the common cap \(M\).

## 2. Prescribed actual exception restrictions for one owner

Work on a fixed cluster, or at the normalized specialization of
one paired cluster pair. The shared edge is normalized exactly as
in 6c6971e WIDTH_GEOMETRY §1: its centre is
\(x_h=x_\alpha+\tau u,\ y_h=y_\beta+\tau v\); the own row/column
equation is subtracted before dividing the endpoint centre radial
by \(\tau\); the other matrices keep their unscaled centre radial.
The two directed shared tests then separate at zero. As functions of
the marks the auxiliary linear equations are regular after this
normalization. Their row replacement is equivalent when \(\tau\ne0\).

Let \(U_i,V_i\) be the two own marked spans of one owner, \(B_i\)
the span of its ordinary second labels, and \((X_j,Y_j)\),
\(1\le j\le m\), its exception labels, jointly independent after
the own projections. Let \(X_*,Y_*\) be the exception spans.
The fixed matrix space of the owner, before the \(N\) exterior
radials, has dimension \(N+d_i\). After projecting off its own
marks the distinct ordinary and radial entries are real cells:
first vectors need independence only within each source group,
while ordinary/special second vectors are jointly independent
by (3). The bridge at an endpoint and the ordinary special tests
fit a rectangle of size at most three and have distinct entries
(6c6971e WIDTH_GEOMETRY §1). The remaining fixed radial tests are
independent scalar evaluations up to capacity. This last claim is
proved separately for each owner, before intersecting its open
with the other requirements: conditional on its own, exception,
ordinary and special labels the remaining named pairs are freely
variable, after the corresponding projections. On any homogeneous
free matrix space rank-one evaluations span its dual, hence
may be chosen successively independent. We do **not** assume
they remain generic conditional on arbitrary extra compatibility
constraints involving all owners.

For \(Y\ge W\), consider the compatible lists of \(p_j=F_i(-,Y_j)\)
and \(q_j=F_i(X_j,-)\) satisfying
\[
 \begin{split}
 p_j(U_i)=0,\quad q_j(V_i+B_i)=0,\qquad
 p_j(X_j)=q_j(Y_j)=0,\\
 p_j(X_\ell)=q_\ell(Y_j)\qquad(j\ne\ell).
 \end{split}                                               \tag{4}
\]
Every such list is attained in the **actual** owner matrix space.
Indeed prescribe the exceptional rows and columns compatibly,
after killing the own spans. Set all ordinary second columns on
\(B_i\) to zero; this satisfies all their ordinary and radial
tests and agrees with the prescribed exception rows by (4).
At any special second column prescribe its normal or normalized
cells: these columns are independent modulo \(V_i+B_i+Y_*\),
and their at most three first vectors are independent modulo
\(U_i+X_*\), because \(a-s-m\ge10\). Hence these special entries
can be realized without changing the exceptional entries.
The remaining homogeneous freedom contains matrices on the
first complement of dimension \(a-s-m\) with second complement
of dimension at least \(b-s-m-v_i-5\). This dimension exceeds
\(r-N\) by (3); the other named radials can therefore have any
required right sides. The full compatible subspace (4)
is attained. Its dimension is
\[
                     m(L-2s-v_i-m+1),
\]
since exactly \(m(m-1)\) independent off-diagonal equalities are
imposed after the own/ordinary vanishings; independence uses the
exception coordinates modulo those subspaces. This is a **lower
bound** on the true image, not an equality with that image.
It leaves room for unknown compatibility between ordinary
first vectors and different owner directions.

For \(m=1\) a stronger calculation is valid, also in the long
low-residual case. After additionally killing the exception's
row and column, \(a-s-1\ge s\) and the checked second-axis room
preserve all ordinary and special cell ranks. Only the one
exception radial equation becomes automatic. Thus the actual
kernel drops dimension by
\((a-s)(b-s)-(a-s-1)(b-s-1)-1=L-2s\), so the actual
one-exception image equals the whole output annihilating just
the own pair spans. In particular for this case no \(B_i\)
vanishing is imposed on \(q\).

## 3. Supports of the actual weighted joint restriction

The exceptional third coordinates are
\(\sum_{i\in\text{cluster}}\lambda_{ji}e_i\), with all entries and
two-by-two minors of \((\lambda_{ji})\) nonzero. The constraints
are therefore the actual sums of the restrictions above, weighted
per position by \(\lambda_{ji}\). For \(m=1\), two owners' images
already span the whole \(L\)-space by independence of their \(2s\)
generic own marks modulo the exception, since \(2s+1\le a\le b\).

For \(m\ge2\), let
\[
   g_*=a-s-m,\qquad \ell=\max(3,\lceil(a-m)/g_*\rceil).
\]
On a support of at least \(\ell\), test any annihilator with
representatives \(u_j\) modulo \(X_j\) and \(v_j\) modulo \(Y_j\).
By taking one \(p_j\) or one \(q_j\) vanishing on the full opposite
exception span in (4), we obtain
\(u_j\in U_i+X_*\), \(v_j\in V_i+B_i+Y_*\) for every supporting
owner. In \(A/X_*\) the intersection across \(\ell\) generic own
\(s\)-spans is zero because their \(g_*\) codimensions sum to at
least \(a-m\). This is an open rank fact about actual disjoint
generic first mark lists: choose bases of \(s\)-planes whose
annihilators span by assigning coordinate functionals, then
intersect all the finitely many required tests.

In \(B/Y_*\) take any three supporting owners. The union of their
displayed second vectors and the exceptions is independent by
\(3(s+\max_i v_i)+M<b\), and no vector label is in all three
displayed owner/ordinary lists. Indeed ordinary sources are
outside the entire receiving cluster and each template serves at
most two owners, whereas the owner groups are disjoint.
Thus their span intersection modulo \(Y_*\) is zero on the same
open, even though the lists can share actual labels. This argument
does not re-randomize an ordinary label for each owner.
The representatives are now in \(X_*,Y_*\); testing the freely
shared off-diagonal scalar \(p_j(X_\ell)=q_\ell(Y_j)\) gives
\(\lambda_{ji}u_{j\ell}+\lambda_{\ell i}v_{\ell j}=0\)
for each supporting \(i\). Two owners and the corresponding
nonzero two-by-two minor kill both coefficients. Consequently
the whole \(mL\)-dimensional output is spanned on this support.

It remains to show the rank needed by the **smaller** supports.
For \(m=2,3\), \(\ell=3\) and the rank from one owner alone is at least
\(2(L-2s-v_i-1)\); for \(m=3\) subtracting this expression from the
dimension in (4) gives \(L-2s-v_i-4>0\). Since
\(\kappa=L-2s-\delta,\ \delta\ge1,\ 2v_i\le P_i\), this is at
least \(2\kappa-P_i\ge d_i+d_{i'}\). Thus a two-owner support has
enough rank; full \(mL\) rank on such a support is not asserted.

For \(4\le m\le M=s-9\),
\((m-1)(s+1-m)\ge2s\) by concavity and the endpoints \(m=4,s-9\).
Thus \(\ell-1=\max(2,\lceil s/g_*\rceil)\le m/2\), since
\(g_*\ge s+1-m\) and \(\lceil(m-1)/2\rceil\le m/2\).
By (3) the rank from **one** owner exceeds \(mL/2\), and any
support of size \(2\le j<\ell\) has
\(\sum d_i\le j\kappa<jL\le mL/2\).
Combining the cases, the actual exceptional rank is at least
\(\sum_{i\in I}d_i\) on every support \(I\) of at least two owners.
No independent rank assertion about abstract contact planes
is used.

## 4. The exact endpoint of the argument

Here is the remaining exterior argument, also appearing in
6c6971e WIDTH_GEOMETRY §4. An inactive singleton has residual zero,
so its \(N\) exterior scalar tests give zero kernel. On an active
cluster a singleton nonzero support must kill a separate exception
as well as the \(s\) own marks, impossible because \(\delta\ge1\)
even if the centre radial is discarded. All unaffected nonzero forms
have rank at least two (a rank-one form kills at most \(L\) of the
unaffected generic radials). At a generic point of a putative
projectivized kernel, exterior label permutations make the
evaluation ranks of every fixed sublist uniform. In the independent
case each of the \(N\) exterior second factors costs \(|I|\)
after fixing all first factors. The rank just proved leaves
relative projective dimension at most
\(\sum_i(N+d_i)-\sum_i d_i-1-|I|N=-1\).

Otherwise choose a uniform minimal dependent sublist of size \(j\ge2\).
Each evaluation is nonzero by symmetry and spanning, and the projective
relation has all coefficients nonzero. Discard the exception conditions
and the other forms for an upper bound, retaining the \(N(j-1)\)
second-factor cost. Constant ratios express one form as a combination
of the others, prescribing one remaining basis form on two owner sets.
Its homogeneous freedom is at most \([N+E-f(2s)+1]_+\le N-mL-K-1\)
(project off the \(2s\) own marks, discarding the specialized centre
radial). The other \(j-2\) basis forms, the \(j-1\) coefficients
and projectivization still give a negative relative dimension
since \(j\le K\) and \(\sum d_i\le mL\).

If a ratio varies, it is pairwise distinct on the generic rank chart
by exterior permutation symmetry. With \(g=a-s\), the corresponding
two weighted evaluations of homogeneous first-form spaces intersect
in dimension at most one. Two independent common words would give
independent linear forms with \(L_1M_2-L_2M_1=0\) on all \(N\)
generic exterior factors, identically by the rank-four quadratic
criterion (\(N\ge4a-6\)); unique factorization of linear forms
would force the ratio constant where \(L_1\ne0\), including at least
two positions. Choose \(2g-1\) positions with full joint rank.
The restricted spaces still have individual rank \(g\)
and intersect in dimension one. For fixed projective coefficients
on these positions, the remaining two forms have homogeneous
freedom at most \(b-2s\): the intersection of the two tensor
product evaluation spaces is the tensor product of the two
intersections (choose adapted bases). Counting the other \(j-2\)
forms, the coefficients and projectivization therefore gives
\[
          -N+mL+(j-1)(2g-1)+b-2s-1<0
\]
by \(N>mL+2aK+b\). Thus the actual normalized cluster matrices
have zero kernel.

For each paired cluster the nonzero limit minor persists to some
nonzero normalization parameter. These are nonempty opens in the
same irreducible original pair space, and the finitely many opens
for all local systems intersect. The projected actual crossed
differences, zeroth arms and exception columns then have a
common full-rank limit, not just separately satisfiable local ranks.
Their regularized limit is obtained by division of genuine
column combinations (6c6971e WIDTH_GEOMETRY §1); a nonzero
minor persists for nonzero deformation parameters. Restore the
radial arms to get full literal rank. The degree-\(\le2abc\)
integer minor gives the grid bound by successive univariate
interpolation, unchanged from the previous width argument.
