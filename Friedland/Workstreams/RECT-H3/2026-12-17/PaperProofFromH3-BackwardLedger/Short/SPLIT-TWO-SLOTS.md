# Short diagonal: actual split-source ranks need at most two slots

This supplement resolves the split-source local input of NEAR_DIAGONAL
in the FIRST_1000 a>=1000 branch, including the odd middle axis at
the first gap. It does not use an unsplit odd-square rank claim or
the SECTOR many-derivative G52B result.

## 1. Proof in the exact assigned-row model

Let a source of M labels send d=1, and consider one target of
middle width K>=3, M>=K. There is at least one unused label at
this target. The last two labels have the same color; if retained,
the previous label has a different color. Let p>0 be the
number assigned to this target and n=M+p<=2K. The formal coefficient
extraction in SPLIT_GLOBAL §4 is used unchanged. In particular these
local tests are not extra derivative rows in the original system.

For a nonzero generator w of the full normalization kernel with
nonzero coordinates and sum zero, put X_i=sum_(j>=i) w_j Y_j.
The transformation from the projected columns Y_i to X_i is invertible.
Row operations at each third label yield the two rows X_i and X_(i+1)
at an active i<M and X_(M-1),X_M at an active i=M, each tensored
with z_i. Otherwise the row is (X_i-X_(i+1)) tensor z_i, with
X_(M+1)=0. Scale X_i by eta^i and undo individual row scalings:
the limiting inactive row is X_i tensor z_i, and active rows
are the unchanged displayed pairs. Each X_i occurs once or twice,
double occurrences at distinct labels. The only possible triple,
at X_(M-1) when the last pair is retained, is blocked by the gap.
X_1 occurs once. No two single-use X_i have the same third label:
an active label always uses at least one double (its successor, or a
member of the terminal pair).

At two slots assign doubles to distinct middle axes, then pair the
singles arbitrarily on unused axes, allowing one unpaired. Since
n<=2K the axes suffice. Give the third labels vectors (1,t_i)
with distinct t_i; this gives n independent rows. If n<2K,
also require the extra diagnostic row X_1 tensor e_2 to be
independent. In that case regard X_1 in advance as double, pairing
its original z_1 with e_2; the same allocation works for n+1
incidences. These are genuine nonzero minor witnesses at nonzero eta.
The private one-slot projection has rank K on a nonempty open,
since M>=K generic ordinary projected vectors span. Intersect
the private, extra-slot and (if required) diagnostic opens before
taking any quotient flag assumptions. The diagnostic is used to
certify that D=span X_1 is not in the residual, not counted as supply.

In the square M=K case one may instead use an actual basis X_i=e_i
directly in the eta limit; a coordinate then contributes independently
one or two rows, so the diagnostic is independent without identifying
some X_i with the same axis. At a nonzero eta the X_i remain a basis.
The actual p-plane R of residual rows in the extra slot misses
D by the diagnostic. Choose alpha annihilating X_1, nonzero on R
and nonzero on each X_i-X_(i+1). Each exclusion is proper in the
hyperplane of such functionals by the basis property and R not
contained in D. Setting w_i=alpha(X_i-X_(i+1)) and
Y_i=(X_i-X_(i+1))/w_i now realizes precisely the witnesses with a
basis Y_i, sum w_i=0 and alpha(Y_i)=1. Thus even the extra
square functional compatibility is achieved by the same example.

## 2. Saturation and common actual quotient maps

For n<2K the residual dimension is n-K. If M>K, the nonzero diagnostic
ensures the residual misses the fixed line D after realization via
the flag-basis change of SPLIT_GLOBAL §3. Full rank of (Y,ones) and
Y|W are nonempty opens, so intersect the witnesses prior to this
change. The stabilizer of D acts transitively on (n-K)-planes
disjoint from it. If M=K, the extra condition of the construction
is R not contained in ker alpha. The stabilizer of D and alpha acts
transitively on this open flag stratum: match bases in
R intersect ker alpha of dimension dim R-1, complete them and
D to bases of ker alpha, and then match vectors in R of alpha-value
one. This preserves alpha exactly. Both actions are realizable by
actual basis changes at the fixed special quotient maps via the
G50B flag isomorphism, not by changing two quotient maps independently.

Consequently the residual map is dominant on that special actual
fibre. On rational charts the nonzero vertical Jacobian minor
remains a nonzero rational function of the actual quotient
matrices and source parameters. A nonzero coefficient after
clearing denominators shows vertical dominance for generic
fixed quotients, by the same characteristic-zero Jacobian argument
as SPLIT_GLOBAL §3. If n=2K no residual or diagnostic is required
and the two-slot rank minor yields the fixed-quotient open directly.
Changing distinct source bases at those fixed quotients does not
change their kernels as subspaces of the ambient middle axis.
Thus the residual actions are independent between distinct sources
*after* taking a common generic quotient, including when a source
is another one's full receiver. This is enough for the actual
cyclic pool and ordinary completion of SPLIT_GLOBAL §6. One still
uses its determinant monomial extraction to make all assigned
single-target rows valid simultaneously and lift to the raw
critical Jacobian.

## 3. Exact leaves and exclusions

In NEAR_DIAGONAL let m=floor((2b+t)/4), h=ceil(a y/4),
y=2b+t-4m, Delta=2m-b; do not confuse Delta with the global
gap t called D by FIRST_1000. If Delta>=0 and a square receiver
with d>0 occurs, the original argument needs a split of m-1
of M=K=m labels, leaving one waste label; this can order the
last pair retained preceded by waste. Here n=2K-1.
If Delta=-1 (t=1 and b odd), the low target K=m+1
receives p=m or p=l=floor(a/4) from high sources with M=m+1.
Both are square with 0<p<K. Each retained high target has
K=m, M=m+1, and p=max(0,m-h+1), so whenever p>0
n=2m+2-h<=2K from h>=2 (in a>=1000, h>=750).
No arbitrary-length split rank theorem is needed. The low
ordinary-only sources with M=m<K=m+1 have free projected labels
because their quotient maps do not enter either active donor's
tested equations; the actual independent-lift argument at the end
of NEAR_DIAGONAL applies. This resolves the local dependence of
this short-diagonal odd-middle-axis leaf without invoking G52D/E.

**Remaining different input:** non-square *unsplit* senders of
NEAR_DIAGONAL with M>K and 1<=d<=K-2 require the effective
private and enlarged ordinary rank and the augmented transverse
rank of G51/G52A. In this application M>=K+d-1, including the
boundary M=K+d-1, and d can be as large as 51 when t<=99. The
quotient q>=2 original-only SECTOR test does not replace these:
the effective third lengths and the diagnostic budget are different.
If d=0 ordinary completion suffices; other genuine terminal
branches and the two-plane G38 alternate middle-axis method are not
claimed here. The short-diagonal proof uses NEAR_DIAGONAL/SPLIT_GLOBAL;
do not insert G38 as an extra dependency for this route.

Status: M, the precise split local bridge and actual fixed-fibre
connection, not a full additional H3 theorem. Uses genuine normalization,
the determinant coefficient, and global pooling from the pinned
SPLIT_GLOBAL. No Lean/remote writes, no finite search.
