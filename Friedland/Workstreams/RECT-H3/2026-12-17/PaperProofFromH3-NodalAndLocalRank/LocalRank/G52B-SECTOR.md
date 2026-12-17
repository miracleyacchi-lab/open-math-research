# G52B original local rank, in the two exact tests used by SECTOR

Take a positive allocated group of p actual labels, d derivatives per
label, n=d+1, and third width ell. Assume d>=1, p>=3ell and ell>=d+2.
Write pn=k ell+r, 0<=r<ell. Then the genuine completed normalized rows
attain rank k ell at middle width k and, if r>0, rank pn at middle width
k+1. The local statement is over R for freely variable projected data and
d-plane W contained in the ones kernel of this group's p entries.
For their application to actual quotients see the common-configuration
paragraph below. No augmented infinity diagnostic is used.

## 1. Exact layout and exponent ranges

Write B for the tested middle width, either k or (if r>0) k+1.
Then B>=k>=3n, and
p-ceil(pn/ell)=floor(p(ell-n)/ell)>=3, so p>=B+3 (the required
source exponent budget is p>=B+2). In particular 1<=d<=B-2.
Set A=min(p,ceil(B ell/n)) and fill the first min(pn,B ell) cells of B
successive columns of ell cells by bins of length A, shortening ONLY
the final bin if needed. Take the last bin as ordinary. There are at
most n bins; the derivative bins are complete. At B=k, the tested
rectangle is filled to a closed last cut, and A>=p-ell/n>=2ell.
At B=k+1 and r>0, A=p and every bin is complete, with only an
untested tail after the last bin. In either case write A=q ell+v
with q>=2 and 0<=v<ell. A complete bin has width q+1 or q+2 when
v>0, and width q when v=0 (all its cuts then align). No argument
below needs nonaligned cuts at v=0.

Each occupied column carries one fixed middle coordinate functional; a
bin's list consists of its incident functionals in layout order.
A shared endpoint has literally the same functional in both lists.
Organize the derivative bins into runs linked by split cuts, in layout
order within each run. Let u be their maximal width. Break the run
before the first maximal-width derivative if needed, then put that run
first in **exponent** order, followed by the remaining runs in any order.
Place the ordinary list first and unscaled. Within each run identify
every outgoing/incoming endpoint of neighboring bins, and concatenate
the runs with no identifications between them. In a complete bin
its first and last endpoints differ, so the final exponent markers a_j
of the derivative lists are distinct. If no derivatives are needed
the construction simply retains the ordinary list.

Before merging the sum of widths is #touched columns plus #split cuts.
Every split is merged except possibly one into the ordinary bin and
one at the chosen break. Thus the used exponents are consecutive in
0,...,p-1, with count <=B+2. The first derivative has width u and
the ordinary list is nonempty, so each final marker a_j>=u>0.
Unused exponents after the last list can receive zero coefficients.

## 2. Exact extraction of the normalized rows

Use distinct nonzero slopes t_i, i=1,...,p, and H0(T)=prod_i(T-t_i).
For 0<=s<p let P_s be the polynomial part of H0/T^(p-s), monic of
degree s. Let w_a extract the P_a coefficient of the polynomial of
degree <p interpolating a vector of values at those slopes. In the
quotient by H0, T P_s=P_(s+1)+constant, with P_p=H0. Iterating,
for 0<=l<=a<p, coefficient extraction on T^l P_s gives exactly
the Kronecker delta for s+l=a: intermediate constants have degree
<l, and after wrapping past P_p only these terms remain. The w_a
for the distinct positive markers are independent and kill ones;
extend them to dimension d in that hyperplane.

Specify the projected middle vectors by
Y_i=sum_s c_s P_s(t_i), with coefficients c_s in R^B, and choose
the perturbation polynomial T^u. The off-diagonal slope quotient
is the usual geometric sum; the completed diagonal is its derivative,
which differs from any other diagonal by an ordinary row. The actual
completed derivative at i for w_a is therefore
  sum_(l=0)^(u-1) t_i^(u-1-l) c_(a-l) tensor z_i.
This is the *included* final-exponent formula: it inserts no unused
slot after a marker.

Give each derivative run a common coefficient scale eta^j, with
earlier exponent runs at strictly higher powers than later runs,
all positive. Ordinary coefficients are unscaled. Divide each
derivative row by its own run scale and t_i^(u-width); for nonzero
eta this is legitimate. In the limit eta=0 the ordinary rows give
exactly their ideal list. A derivative of width u gives its ideal
list; a shorter one at a run start also does, since its extra first
coefficient comes from a smaller scale. (The first derivative is
maximal, so this coefficient never comes from the ordinary list.)
A shorter derivative inside a run gives its ideal list plus exactly
T^(-1) times its preceding bin's penultimate coefficient. Each
claim follows directly from the single length-u window ending
at a_j, including the one identified endpoint.

## 3. Ideal kernels and the leakage test in layout order

Let U and V0 be the first ell-v and last v third-coordinate spaces.
Let S send each coordinate forward by v positions cyclically, after
an invertible diagonal scaling. Form
H(T)=I+S diag(T^q I_U,T^(q+1) I_V0).
Its determinant is degree A, with simple nonzero roots: each
permutation cycle contributes a binomial of positive degree, and
cycle products of weights can be chosen to make their root sets
disjoint. At each root H has corank one, by simplicity. Use these
A roots as the first slopes and their left nullvectors as the
corresponding z_i; use extra distinct nonzero slopes if necessary.
This witness may be complex, but its nonzero rational minor
has real coefficients, so a real point exists on its nonempty
rank open, after clearing denominators and maintaining distinctness.

For an ideal bin let F(T) be the third-vector polynomial of its
hypothetical annihilator's incident column coefficients.
The tests on the A chosen slopes are precisely F=H G for a
polynomial vector G. Indeed adj(H)F vanishes at all of the simple
roots exactly under these nullvector constraints, so division is
exact. If the bin width is w, then deg G_U < w-q and
deg G_V0 < w-q-1. To see this without assuming generic matrix
coefficients, the leading column directions of S are independent;
the maximum degree from the shifted term in H G is at least
q greater than the degree of G, so cannot be canceled by G.

For v=0 width <=q forces zero throughout. For v>0 induct across
cuts in **layout** order. At an incoming split let s be the number
of cells of its column on the incoming side of the current bin's
layout segment (its still unused capacity at this cut), with
s=0 denoting no incoming split. The shared incoming column vector
lies in the last s coordinates.
* If s=0 a complete bin has width q+1, G constant in U, and the
  outgoing vector is S G in the last ell-v coordinates.
* If s>v, the complete bin has width q+1 and G in U intersect last
  s coordinates. The outgoing vector S G lies in the last s-v.
* If s=v there is a closed outgoing cut, and that intersection is
  zero.
* If 0<s<v, width is q+2, G=u0+T u1+w0 with u0,u1 in U and w0 in V0.
  The incoming constant forces u0=0, w0 in last s. The outgoing
  S(u1+w0) lies in the last ell-v+s.

The outgoing vector in every split case determines the whole bin
on this restricted space. At a closed cut, backward substitution
kills the preceding linked chain. At B=k the ordinary bin ends at
a closed cut. If it is shorter than A, its width is <=q (zero) or
q+1. In the latter case with incoming split, the length is q ell+s,
so s<v, and G in U intersect last s is zero. Without incoming split,
width q+1 would require length (q+1)ell>A and cannot occur.
With no truncation use the complete-bin rule. Thus the entire kernel
is zero at B=k. At B=k+1 all bins are complete and the kernel
injects into the untested tail (last s coordinates of the split
column and all entirely untouched columns). Its dimension is bounded
by the number of unused cells B ell-pn. Extra slopes cannot lower rank.

It remains to justify using these ideal equations for the actual
limit: at each complete predecessor of width q+1,
F=G+T^q S G with G constant in U, so the penultimate coefficient
at q-1 is zero since q>=2. At a complete predecessor of width q+2
the incoming support already gives u0=0, and
  F=T u1+w0+T^(q+1)S(u1+w0),
so the penultimate coefficient at q is zero. These are precisely
the possible leaks from §2. Induction in layout order (not exponent
order) therefore gives the same kernel on the A selected slopes as
the ideal system. The converse also holds because all ideal equations
annihilate the same leaked coefficients. The ordinary bin has no leak.
The derivative vectors used are actual elements of W; if fewer than
d are needed the added vectors only increase rank. Nonzero limiting
minors of these rescaled rows persist at some nonzero eta. The
universal row/column upper bounds match the ranks obtained.

## 4. Actual quotient compatibility in SECTOR

These witnesses use only (Y_i,W,z_i,u_i,v_i) for one group. At a
given receiving owner g, the ordered exterior path excludes g and
g-1. Fix the actual quotient P_g. After choosing an independent
middle basis for one source with its prescribed generic Y=P_g[y_i],
the physical subspace associated to W is its basis image I. Choose
the next owning span as I plus a complement of the source span
(with complementary vectors freely shifted by source vectors).
The intersection of the two owning spans is exactly I, so the
kernel of the next quotient restricted to the source basis is
exactly W. The shifts and surjectivity of P_g on the source give
a surjective P_g on the next owning span where rank(P_g|_I)
is min(d,K_g) and M_next>=K_g. Choose its ordered basis to match its
prescribed surjection. At the end of the path no omitted edge is
required to realize this target's test. Third factors for exterior
labels do not enter this target's removed span, so their projections
are free. In particular no independent choice of two unrelated
quotient maps at overlapping owners has been assumed.

The sparse group W in §§1–3 (supported on p allocated labels and
annihilating ones) need not satisfy generic rank conditions of the
path specialization at the witness point. It gives a nonzero minor
on the space of free projected data and W in the ones kernel; this
space is irreducible by the affine spaces and Grassmannian, and the
path works on a dense open there. Specialized projection witnesses
to widths k and k+1 can therefore be combined with simultaneous
realizability and path surjectivity, using fixed coordinates for the
projection from the larger to the smaller local width. The exact
deformation supported on allocated labels only is the double
perturbation and slope limit of SECTOR §1, as connected in the
pinned handoff; here the completion of the diagonal uses actual
ordinary rows. At distinct nonzero final parameters the selected
rank minors come from genuine normalized rows. This local supplement
does not re-prove the initial tangent normalization, transport/Hall,
or non-SECTOR branches.

Status: M, for the two local tests actually used by SECTOR. No finite
search, Lean, repository changes, or whole-H3 assertion.
