# Central X.2: exact common chart, Hall bounds, and replay boundary

Baseline 37262c215f3609d7df60dfcd04c972099412ed9e, Continuation-0245/Central.
Source: user-uploaded Friedland-V24(1).pdf, SHA-256
62cc2b8926c81905e6f73a6e9d20e2b5d079504a39cccad86a96ef0c82669cad.
Printed pp. 368–369 (§8.44), 376–380 (§§8.49–51), 778–780 (X.1–X.2).
The analysis below is not a Lean acceptance or a new cut.

## Allowed coordinate family (specific construction / exact obligations)
For each owner u start with independent columns A_u in C^b spanning U_u;
rank equality for each required pair is M_u + M_v - b for the
intersection. For B=u+k+1, require the two true intersections
T_u=U_u∩U_{u+1} and S_u=U_u∩U_B be disjoint, each with the exact
dimension required in (77). Their bases are rational in A_u,A_{u+1},A_B:
solve [A_u,-A_v](x,y)=0 using a full pivot block and take A_u x.
Appending chosen columns of A_u to ordered bases of T_u and S_u gives
a b×M_u matrix Cphys_u for the same U_u (not another receiver frame).

In exact owner label space E_u=C^{M_u}, with the original basic/q/star
partition, choose W_u via a rank-d_u matrix on the basic coordinates,
choose W'_u inside it via a rank-(d_u-r_u) matrix if e_u=1, and take W'=0
otherwise. Set S0_u=D_*W'_u. In E_u/S0_u choose the required extra summand
of N_u/S0_u rationally by choosing its columns and a pivot extension.
The equalities/avoidance required are:
  N_u ⊓ W_u=0; N_u ⊓ D_0W_u=0;
  N_u ⊓ D_*W_u=S0_u (special only).
These are relative nonzero minors once S0_u⊂N_u is built in, not
conditions asserting that arbitrary W,W',WC choices happen to satisfy
closed equations. Existing paired-coordinate W witnesses and
`select_outgoing_kernel_77_0245` source are tailored to these checks.
Append actual coefficient basis columns to W_u,N_u to form invertible
Ccoef_u. Select arbitrary X,Z and invertible A,C,E in upper matrix
[[A,0,X],[0,C,Z],[0,0,E]] with block columns W_u,N_u,complement.
Set Ψ_u=Cphys_u·[[A,0,X],[0,C,Z],[0,0,E]]·Ccoef_u^{-1}.
This realizes *all* isomorphisms onto U_u with Ψ_u(W_u)=T_u and Ψ_u(N_u)=S_u
on the specified patches; invertible blocks are exactly the isomorphisms
on the two subspaces and the remaining quotient. In particular the full
neighbor kernel is literally W_u; outgoing (77) follows from the three
displayed incidences using the true quotient. A separately chosen WC_u is
an extension of the W'_u basis in the same W, not an independent space.

The source clauses to supply next: finite pair/triple rank witness
products for all actual owners, exact rational chart readback for Ψ_u and
this recorded W/W'/WC, and after fixing one receiver the joint realizability
of its (78)+B′ witness while keeping these actual incidences for other
owners. The arbitrary owner A_u are shared by *all* receivers; isolated
receiver choices must be shown to extend to, or yield a nonzero polynomial
on, that same family. The coordinate formulas above specify the chart,
but its Lean instantiation and nonzero obligations are not yet accepted.

## Fixed chart versus allowed relabeling
Do not assert that one cofactor pivot survives arbitrary basic
permutations. At the incidence-data level, permute the physical ordered
columns Ψ_u and all basic slopes, retained third values, speeds and
coefficients together. Under the corresponding permutation Π on E_u,
W,W',N,WC transform by Π and D_*,D_0 by conjugation. Thus the three incidence
equalities survive and each H₀/whole-free-column span is transported with
the original relabeled subset. This also preserves the GL-formula's domain
as an incidence problem, but not a fixed list of Gaussian pivots.

Preferred finite algebra repair: choose echelon/reference pivots on free
matrix parameter spaces; prove each needed permuted chart minor is a
nonzero rational function by undoing the action on the admissible data
and using the appropriate pivot chart. On the common dense patch for the
finitely many actions, take products of all required numerators and
denominators. A finite union of unrelated charts alone is insufficient:
the change-of-chart equality and generic overlap must be shown in the
underlying shared free matrix parameters as §8.44 describes. For max
rank covariance one may instead transport the symbolic ranks across
these rational changes of coordinates; this avoids an unnecessarily
strong hInv on all points of each fixed patch. The staged 0245 R2 consumes
a *polynomial* origin, so the rational Ψ chart additionally requires
denominator synchronization, clearing and nonzero-scaling readback;
do not silently identify an inversion with a polynomial expression.

## Exact all-subsets Hall inputs and original columns
Use only original basic labels of owners outside {g,g−1,i}; excluded
owners have count bound 0. Mark ordinary exactly those also distinct
from j=i−1. For each ordinary u it suffices to exhibit one actual K-set
of basic labels with independent projected second columns: g distinct
from u,u+1,u+k+1 means Ψ_u is picked without U_g and U_g can be chosen
complementary to those K columns. Read that minor on the common family;
same-count maximum transports full rank to any K-set. Do *not* equate
H₀ plus these whole free columns to the matrix with stored fixed z.

For exception j choose generic onto Y:E_j/S0_j→V, with S0_j=0 if inactive.
Its restriction to the image of the basic coordinate subspace has rank
min(K,p_j−d_j+r_j) if active; all ordinary/exceptional restriction ranks
can be made jointly maximal by the product of the relevant actual
minors. The lift required by §8.51 is simultaneous with the i-row witness:
lift YW_j into fixed U_i under P_g, choose U_j with that literal
intersection, and extend Ψ_j keeping the existing correspondence on W_j
and P_g Ψ_j=Y. Generic onto Y alone is not enough to assert this lift or
the independence of the secondary stripes in (78).

The exceptional corner of X.1 is verified mathematically by the
literal full-free span attached to B′=span of the original projected
j-basic vectors. The empty corner contributes 0. The nonempty corner
contributes at least dim(B′⊗C^ℓ)−dim H₀ = δ_g−B_jℓ. Hence the second
X1 inequality δ_g≥p_j+B_jℓ gives the required exceptional p_j bound.
No old full saturation (76) is demanded on that exceptional corner.
The first inequality δ_g≥(a−4)K+p_j is the X.1 box budget. True (78)
rank supplies δ_g, not a separately entered integer. Exact adjacent
exchange submodules are in staged X2ActualExchangeRanks0245 R2.
Use accepted x1_rank_envelope_of_actual_exchanges0113 then Rado.

If basic roster cardinal m'≥δ_g, accepted literal_hall_rado0245 /
native_rado_install_span0245 suffice after the above actual profile.
If m'<δ_g, all m' original basic slots must be kept independent
(the source X2LiteralUnderfull0331 uses the accepted 0134 Rado on this case).
One still needs actual spare-slot maps and count, from the complementary
basis degrees of freedom: accepted complete_with_actual_unused_slots0134
has an onto hypothesis for each used auxiliary slot after quotienting by
H₀ and already selected columns. If the original slots are variable
pure products rather than one fixed linear full-space slot map, first
exhibit the pure-product choices by the multilinearity argument of §8.44
and preserve the actual owner-basis minor. No fake full-space slots.
The last continuation to η/θ/δ and original GridSpan is another obligation.

## Clearing the concrete rational chart without changing the span

If a fixed physical pivot chart gives raw coordinates x_l = n_l/d with one
common polynomial denominator d (multiply individual denominators first),
a profile entry P=sum_α p_α X^α has cleared pullback
    P^# = sum_{α ∈ supp(P)} p_α d^(N−|α|) ∏_l n_l^(α_l)
for N at least the largest monomial total degree among entries and
subsets (a finite family). Under d(t)≠0, P^#(t)=d(t)^N P(x(t)).
A single scale d(t)^N on the evaluated matrix, or the same scale repeated
for each original column, preserves rank by
rank_eq_of_nonzero_column_scale0203. This handles the rational Ccoef and
cofactor bases before applying native_profile_rank_read0245, and does not
alter the already accepted dY,dZ/slope numerator treatment. Neither a
polynomial embedding of the whole inverse map nor genericity of arbitrary
ambient W records is required for this calculation.

For the exceptional corner use literal V=(I→K), Z=(J→K): the span of all
free columns of the complete j-basic roster equals the functions
M:I×J→K such that M(·,z)∈B′ for every z:J. Forward implication is
columnwise (M(·,z)=c(z)y_l). Conversely choose coefficients for every
M(·,z) in the *same* generating list y_l spanning B′, then bundle the
coefficients of each fixed l into one actual vector in J→K. This gives the
literal linear equivalence with J→B′ and dimension (K−B_j)ℓ without
conflating fixed stored z with free z. The quotient rank lower bound then
uses image dimension = domain dimension−kernel dimension and
ker(H₀.mkQ|this span)⊂H₀. The algebraic X.1 consumer need only consume this
one exception and the actual K-column witnesses.
