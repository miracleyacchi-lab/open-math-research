# RECT-H3: removing the width restriction by a common-evaluation pole lift

[Exact target](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3).
Write \(L=a+b-2,\ n=\lceil abc/(L+c)\rceil=kc+y,\ 0\le y<c\),
and \(d=ab-n-kL\) (the residual \(\Delta\), not the grid size).

**Theorem.** For every \(4\le a\le b<c<(a-1)(b-1)\), the H3 conclusion
holds if **\(d\ge3,\ k\ge3d\)**. In particular neither parity nor \(L\)
has an extra restriction. This is a paper argument, not a Lean verification.
For \(k\ge72\), §§5–6 also include \(d=1,2\) and \(d\le0\) separately. It extends [M, the multiple-collision argument at 8afc90b](https://github.com/miracleyacchi-lab/open-math-research/blob/8afc90b150664799c70e7b6f104609c66135d276/Friedland/Workstreams/SHARED-GEOMETRY/2026-12-14/astra-ultra-integrated/RECT_H3_MULTI_COLLISION.md).
The input from M is its elementary incidence argument, forest count, matching
and actual-arm realization, with the generalizations and constants justified
below. The lift here works after the source coefficients have been mixed.
It does not assume a projected rank conjecture or use a private proof archive.

## 1. Local statement and stopping rule

We use the definitions of M §§1,4,5. For convenience: take \(n=ab-kL-d\)
generic pairs in dimensions \(a,b\); their common annihilator is \(W\).
Each active group \(i\) has \(k\) pairs whose spans are \(X_i,Y_i\).
The space \(B_i\subset W\) kills \(X_i\) on the left and \(Y_i\) on the right;
\(K_i\subset B_i\) also kills its donor rectangle (the \(k\) by \(k\) cross
cells of group \(i+1\)). Use an active path \(1,\ldots,s\) with group
\(s+1\) available as last donor, or a cycle of \(s\ge4\) groups. Designate
\(t\) other pairs as outputs \((p_h,v_h)\), \(1\le t\le d\). Assume there
are enough pairs for the indicated distinct labels. The mixed equations
in M §5, after the first owner degeneration, have for each donor and
each \(l\ne m\) the form
\[
 F_i(x_l,y_m)+\sum_{j\ne i,i+1}
  \frac{w_{lj}-w_{mj}}{\lambda_l-\lambda_m}\,F_j(x_l,y_m)=0 ,
 \qquad F_i\in B_i.
\]
Here \(j\) runs over active indices and the labels \(l,m\) are in that
donor. All weights are genuine parameters; the \(\lambda\)'s are distinct
within a donor. The solution space has generic dimension \(sd\), as seen
at zero mixing from \(K_i\) and the independent off-diagonal equations.
The map to be made maximal is
\[
 (F_i)\longmapsto
 \left(\sum_i z_{hi}(F_i(-,v_h),F_i(p_h,-))\right)_{h=1}^t ,
 \qquad \text{target dimension }tL .
\]
We prove rank \(\min(sd,tL)\) for the base below and for the paths used
in induction. A longer path can preserve an already surjective test:
append groups at its end and set all additional mixing coefficients to
zero. The old terminal donor becomes active without changing its old
donation. Genericity follows by open rank conditions.

Initially \(a\ge2k+1,L\ge6k-2,n\ge k(b+1)\), by M §1.
To plan induction, reduce the larger of \(a,b\) by one, interchanging
the axes as needed, whenever the reduced parameters still satisfy
\[
                         n\ge k(L+2)+d .                           \tag{1}
\]
Here \(k,d\) stay fixed and \(n=ab-kL-d\) is recomputed. Equivalently
(1) says \((a-2k)(b-2k)\ge4k^2-2k+2d\); along the descent both
dimensions remain \(>2k\), and \(L\ge6k-2,\ n\ge k(b+1)\) persist.
At the stop, with \(a\le b\), one has
\[
              6k-2\le L\le 4k^2+2k+2d.                            \tag{2}
\]
Indeed for \(u=a-2k,\ v=b-2k\), \(u(v-1)<4k^2-2k+2d\),
and \(u+v\le u(v-1)+2\) when \(v\ge2\).
The case \(v=1\) also satisfies the upper bound.
If at least one reduction was made, the base still has (1), hence paths
through \(s=L+1\) are available. We only need cycles in the no-reduction
case: for an actual single output block containing all \(c\) groups,
\(y=t\le d\) implies \(c\le L\), so \(n=kc+y<k(L+2)+d\).

## 2. Constants for the base

Set
\[
 R=\lfloor k/2\rfloor+1,\quad
 h=\max(0,\lceil L/R\rceil-d),\quad P=\lfloor(L-h)/d\rfloor,\quad
 M_0=\max(1,\lfloor k/12\rfloor),
\]
\[
 J=\binom{2d-1}{2},\quad
 B=d+(k-2M_0+2)(k-2M_0+1)-2J,\quad
 q=\max(2,\lceil L/B\rceil),\quad z=\lceil L/q\rceil,\quad m=\max(q,R).
\]
The estimates used below are
\[
\begin{gathered}
 B>0,\quad d\le z\le B,\quad \max(z,d+h)\le L-2k,\quad m\le2k,\\
 n-h\ge(m-1)(L+2-(m-1)),\qquad n-h-2mk-1\ge L+m,\\
 kL-4k^2+2k\ge L+m,\qquad n-h\ge(P+1)k+1,\qquad P\ge3.
\end{gathered}                                                     \tag{3}
\]
For \(2L>kd\) we have \(P\ge q,\ (P-q)M_0\ge h+d-1\).
For \(2L\le kd\) we have \(d\ge12,k\ge36,q=2,P\ge17,16M_0\ge k\).

Here are details verifying uniformity. For \(k\ge40\), \(B\ge
 k^2/4-5k/6>k^2/5\) since \(d\le k/3\), \(J<2d^2\).
Using (2) gives \(q\le 2+5L/k^2\), and in fact
\(B\ge(1/4-5/240)k^2,\ L\le4.075k^2\), so \(q\le18\le R\).
Then \(z\le B,\ z\ge L/18\) (if \(q=18\), \(L>17B\);
in general \(q\ge3\) gives \(z>B/2\), hence \(z\ge d\); for \(q=2\)
use \(L\ge6k-2\)). Also \(z\le\lceil L/2\rceil,\ h\le2L/k\le9k\).
Using \(n\ge k(L+2)/2\), the rank estimate in (3) follows from
\(9k\le k^2/4\); the other size estimates follow by substituting
\(m\le k/2+1,\ P\le L/3,\ L\ge6k-2,\ d\le k/3\)
(and \(h\le2L/k\)). For \(2L>kd\),
\[
 P-q\ge(1-2/k-5d/k^2)L/d-3
 \ge (1-11/(3k)-6/k)L/d\ge(2/3)L/d .
\]
Here \(h+d-1\le2L/k\), including when \(h=0\).
For \(2L\le kd\), substitute \(L\ge6k-2\) and \(d\le k/3\) directly.
For \(9\le k<40\) the attached elementary integer check verifies (3)
and the two alternatives over (2), using
\(n\ge\max(\lceil k(L+2)/2\rceil,(k+1)L-4k^2+1-d)\);
the second bound follows from \(a,b\ge2k+1\).
These 602,932 constant triples are not searches for tensor witnesses.

## 3. A cut lemma with actual extra pairs

Fix a single output with projection \(E\) as in M §1. We use two
variants of its §2 interpolation argument:
* Temporarily erase \(h\) diagonals not among the selected own and
  donor labels or the output; take all donor cells zero, obtaining
  spaces of dimension \(D=d+h\).
* Erase none and permit \(z-d\) chosen ordered off-diagonal donor cells
  to be free in each space. This gives \(D=z\).

For either variant, on any \(l\le\lceil L/D\rceil\) selected groups
the dimension of the sum of their images under \(E\) is \(\min(lD,L)\).
Indeed \(l\le m\). Freeze these groups, their donors (\(f\le2mk\)
diagonals total) and the output, leaving \(N=n'-f-1\ge L+m\) other
diagonals, with \(n'=n-h\) or \(n\). The pre-cut spaces have dimension
\(N+D\) and image \(V_i\) of dimension \(L-2k\): the designated donor
entries remain independent both before and after quotienting by the two
output lines, and other frozen diagonals impose independent tests.
Any two spaces intersect in dimension at most
\[
 \max(0,N+d+(n-n')-kL+4k^2-2k),
\]
by keeping just the own conditions and remaining frozen diagonals.
Thus their sum has dimension at least \(N+lD\) by (3) and
\(lD\le L+D\). The first rank estimate in (3) gives minimum nonzero
rank \(m\) or higher for forms vanishing on the \(n'\) generic pairs.
As in M §2, a minimal relation on \(j\ge2\) spaces would have projective
dimension at most \(j(N+D)-(N+lD)-1\) before the \(N\) free diagonals,
each of which costs \(j-1\) by the common-zero lemma of M §1 on the
high-minimum-rank locus. This is impossible generically. For a relation
of images, the cost before the diagonals is \(L\) on \(j\ge2\) spaces
(two own-restricted images span), and the free cost is \(jN\), giving
generic projective fiber dimension at most \(jD-L-1\). A singleton is
injective by \(D\le L-2k\). This proves the claim.

Consequently at the **original** number of pairs, any consecutive
\(p\le P\) groups are jointly injective at one output. Indeed their
own and donor labels use at most \((p+1)k\) pairs, leaving room for
the erased \(h\) by (3). The enlarged images \(U_i\) have every
nonempty subfamily \(I\) spanning at least \(d|I|+h\) dimensions:
use the preceding claim up to saturation and \(pd+h\le L\).
Select \(d\) vectors from each \(U_i\) jointly independent and extendible
by \(h\) further vectors from *each* individual \(U_i\) separately.
This is linear Hall–Rado for the repeated list with the extra \(h\)
copies of the chosen space, followed by intersection of finitely many
nonempty opens. For completeness the independent representative criterion
follows by induction: split off any proper nonempty tight list and pass
to its span quotient; when all proper inequalities are strict, choose a
nonzero first vector and quotient by its line. Hence a generic codimension
\(h\) plane containing the selected \(pd\)-space meets each \(U_i\)
exactly in its chosen \(d\)-space. These common cuts are realized by
putting the erased pairs at \((p_*,v_*)+\epsilon(\alpha_j,\beta_j)\)
near the fixed output. Subtract its diagonal equation and divide by
\(\epsilon\); the limits are arbitrary common linear functionals on the
output space. The full rank persists at nonzero \(\epsilon\), thus at
generic labels. No appeal to arbitrary independent cuts is made.

## 4. Completing the base

The forest bound of M §3 applies with \(R\) in place of its \(r\):
\(n-k\ge kb\) still gives this minimum rank. The two spaces after
a donor is erased have zero intersection since
\((a-2k)(b-2k)-n+3k=-kL+4k^2-k+d\le0\).
The ordinary-edge incidence uses only \(R\ge5\).
From \(v(R-2)+g\le2d-2\) we get \(v\le1\); for \(v=1\) use
\(g\le 2d-R\) and \(k<4d\), hence
\(k-1+\binom{g+1}{2}\le J\)
(directly for \(d=3,k=9,10,11\), and for \(d\ge4\) use
\(g\le\lceil d/2\rceil-1\)). Thus at most \(J\) unordered pairs
are bad for any two eligible nonzero components.

At zero mixing any nonzero kernel tuple has at least four nonzero
components by the original single-output incidence argument above
with \(D=d\), no erasures, on up to three arbitrary groups. For
\(2L>kd\), if \(s\le tP\), split the path or cycle into consecutive
chunks of at most \(P\) for the \(t\) outputs. By §3 we have injectivity
on specializing the weights, thus generically. If \(s>tP\), use \(tP\)
consecutive groups to obtain rank at least \(tPd\). The rank shortage
relative to maximal rank is at most \(t(L-Pd)\le t(h+d-1)\).
For \(2L\le kd\), instead use M §4 with \(P=\lfloor L/d\rfloor\):
for \(s=tP+w,\ 0\le w\le t\), the shortage is at most
\(\min(w(d-x),(t-w)x)\le td/4\), where \(x=L-Pd\).
This covers either side of saturation, and \(s\ge t(P+1)\) already
gives surjectivity. The one-output interpolation up to saturation
required here is exactly §3 with \(h=0\).

Use the greedy repair of M §§4–5, stopping at maximal rank rather than
necessarily injectivity. While both residual kernel and cokernel are
nonzero they supply the same test tuple and nonzero functional on the
cokernel annihilating the current repair. Each donor may supply \(M_0\)
disjoint matched pairs; whenever still usable it retains at least
\(k-2M_0+2\) untouched labels. After excluding the bad pairs, each
source has at least \(B-d\) free ordered cells. Permit any \(z-d\) of
them. Their restricted space together with \(K_i\) gives dimension \(z\);
by the second variant of §3 any \(q\) such spaces span a whole single
output, hence any \(tq\) span all outputs at generic weights by allocating
\(q\) per output. The choices of cell sets are finite. There are always
at least \(tq\) usable donors: in the first case at most
\(t(h+d-1)/M_0\le t(P-q)\) are exhausted; in the second at most
\(td/(4M_0)\le4t/3\), with \(s>tP\ge17t\).
Thus some admissible pair and input component give a nonzero repair
modulo the current image. Greedy rank increase, matching realization by
separate collision centers and the Schur complement are exactly M §§4–5.
This proves the local maximal rank assertion on the entire base.

## 5. One-step growth even after mixed collisions

Suppose (1) at the **old** dimensions and take any available path
whose test has maximal rank. We can grow \(b\) by one, adding \(a-k\)
generic diagonal labels, without changing \(s,t,k,d\); rank grows by
\(\min(t,\dim P_*)\) for the old test kernel \(P_*\).

First, for generic old parameters every nonzero kernel tuple has
components spanning at least \(t\) dimensions. At zero mixing any \(t\)
or fewer \(K_i\)'s are in direct sum as spaces of forms. To verify this,
use the minimal-relation argument of §3 without erasures, this time
with \(l\le t\le d\). Here \(N\ge k(L+2)+d-2dk-1\ge d^2\) and
\(kL-4k^2+2k\ge d^2\), which suffice for the sum bound \(N+ld\).
Minimum rank is at least \(R\ge t\). Each single \(K_i\) maps injectively
to any output as \(d\le L-2k\). With generic weights, every set of at
most \(t\) groups has injective test by assigning them to distinct
outputs. Hence at zero mixing each nonzero tuple in the kernel has
at least \(t\) independent components. Failure is projectively closed:
impose the test, own, diagonal and mixed equations and vanishing of all
size-\(t\) minors of the array of components, in projective tuple
coordinates, then project. Thus the assertion persists generically,
including where the mixed rank is maximal.

Write \(j_*=\min(t,\dim P_*)\). For a general pair \((v,z_*)\), the
scalar tests \(F_i(v,z_*)\) jointly have rank at least \(j_*\) on \(P_*\).
Indeed fix a \(j_*\)-plane in \(P_*\); a nonzero tuple has \(t\)
independent components with minimum rank at least \(t\) throughout
their span, since they lie in \(W\). Their common zero locus costs
at least \(t\) by M §1, more than the projective tuple dimension.
Select \(j_*\) distinct coordinate tests giving independent functionals.

Choose a generic \((a-k-1)\)-plane \(U\) and take \(v\) general in it.
For each group let \(\ell_i\) annihilate \(U+X_i\). Any \(k+1\) or
fewer such covectors in \((\mathbb C^a/U)^*\) are independent:
for fixed \(U\) the projected own \(k\)-planes are independent generic
hyperplanes as the labels vary. Also
\((z_{hi}\ell_i(p_h))_{hi}\) has every set of at most \(t\) columns
independent by the free weights. These open conditions coexist with
the previous ones since \(v\in U\) can be chosen on an irreducible
flag parameter space dominating the vector space of \(v\).
Here \(j_*\le t\le k\). Choose \(w_0\) annihilated by precisely the
selected \(\ell_i\)'s among the list, then \(w=w_0+\sigma w_1\) with
\(w_1\) generic. For small nonzero \(\sigma\) none vanish on \(w\).

Let \(e\) be the new second-axis coordinate. Add pairs \((u,e)\)
for a basis \(u\) of \(U\), then one pair
\((v+\tau w,e+z_*)\). These are \(a-k\) actual diagonals. All old
labels have zero new coordinate. Each old mixed solution has a unique
extension with new column
\[
 f_i=-\frac{F_i(v+\tau w,z_*)}{\tau\ell_i(w)}\,\ell_i.
\]
Indeed \(f_i\) must kill \(U+X_i\), and the final added diagonal fixes
the scalar. The donor equations are unchanged. The enlarged test
retains the old outputs and gains \(t\) entries
\((\sum_i z_{hi} f_i(p_h))_h\). On \(P_*\), multiply these by
\(-\tau\sigma\), first let \(\tau\) tend to zero, then \(\sigma\)
to zero. The limiting map is the sum over selected \(i\) of
\[
       (z_{hi}\ell_i(p_h))_{h=1}^t
                     \frac{F_i(v,z_*)}{\ell_i(w_1)} .
\]
Both the columns and the tests are independent, giving rank \(j_*\).
The same minor works for some nonzero parameters. The extended
solution dimension is unchanged at this witness by the explicit
unique extension, so the rank bound persists generically. This proves
the step, also trivially when \(j_*=0\).

To iterate, at each old format with (1) we may first append an
additional group to an already saturated path if required.
Indeed \(\lceil t(L+1)/d\rceil\le L+1\), and (1) supplies exactly the
needed path-label allowance. Thus from maximal rank at all path sizes
through \(\lceil tL/d\rceil\) at the base we obtain the same at the next
width through \(\lceil t(L+1)/d\rceil\). Axis swaps are harmless.

## 6. Small residuals for large \(k\), and global conclusion

The same proof covers **\(1\le d\le2,\ k\ge72\)** with a simpler base.
No erasures are needed. Use §3 with \(D=d\) up to \(R\) groups
(no saturation claimed beyond them), and with \(D=z\) for the restricted
spaces. The size estimates used in that incidence follow as in (3)
with \(h=0\), \(q\le18\): now \(Rd\le L\).
The forest proof gives \(J=0\) for \(d=1\), \(J=3\) for \(d=2\), with
no degenerate vertices possible. If \(s\le tR\), there is direct
injectivity by output allocation. Otherwise even the crude shortage
bound \(sd\) exhausts at most \(sd/M_0\le s/2\) donors; the remaining
\(s/2>tR/2\ge18t\) suffice. Use §5 unchanged.
For **\(d\le0,\ k\ge72\)** simply use the cycle with zero mixing, distinct donor slopes, and arbitrary third factors for the \(y\) extra labels (only their diagonal tests are used):
own and donor vanishing leave dimension \(\max(0,d)=0\).
Indeed \(a>2k\) still holds, since \(ab>k(L+c)-3\) by the ceiling,
whereas \(a\le2k\) would give \(k(L+c)-ab\ge k(a-1)\).

For \(d>0\) divide the actual \(y\) output points into blocks of
\(d\) and a last positive remainder if needed. Each has capacity
\(\lfloor tL/d\rfloor\) groups and the capacities sum to
\(\lfloor yL/d\rfloor\ge c\). Assign consecutive groups up to these
capacities on a single cycle; empty blocks need no test. If a block
contains all groups and \(y>d\), split the assignment between at least
two positive-capacity blocks so no cycle induction is required.
For a proper path its terminal donor may be in the next block;
each donor still controls only one target. All local generic conditions
intersect on the actual pair space, and each block has independent
mixing parameters for its donors. M §5 now gives vanishing conormal
from the genuine three arms and the degree-\(2abc\) interpolation
argument gives fixed factors in the official grid.

Thus this argument needs no upper bound on \(L\) or \(c\). It leaves
in particular the range \(d>k/3\) to other arguments. No assertion of
a complete H3 proof, priority, or official acceptance is made.

