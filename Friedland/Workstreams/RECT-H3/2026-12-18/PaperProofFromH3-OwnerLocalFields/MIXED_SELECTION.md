# FORTYEIGHT genuine mixed selection: relation, grouped cost, and clipped projection sharpening

Scope: audit and extension of FORTYEIGHT §2 at research snapshot
\(\mathtt{b79ecd40}\). The genuine running contact spaces, their
constant-rank generic parameter family, and nonstationary first
velocity at a singleton label are pinned inputs (CONTACT_FLAG,
LIFTS, OLD_CODE_GROWTH §1 and corrected STATIONARY_FOURIER).
No new numeric boxes or complete H3 claim. The original mixed
selection follows strictly from the proof below.

## Mixed selection with projected losses

Let \(A,B\) have dimensions \(a,b\), with \(r\) genuine marked pairs
and independent radials \(R_j=x_j\otimes y_j\). Write \(V\) for
the quotient by all radials. In the FORTYEIGHT regime \(E>3b>L\):
the remaining \(r-1<(a-1)(b-1)\) radials at any mark are independent
after quotienting by its ordinary affine matrix tangent, by the
generic rank-one sample open in the product quotient. Therefore this
tangent meets the radial span only in its own radial line. Its
projective first and second velocities can be read intrinsically
from the projected pair tangent.

Choose \(f\) full labels, each carrying a prescribed or generic
constant-dimension family of contact subplanes \(J_i'\subset J_i\)
of dimension \(m_i\) (the whole plane is allowed). Denote the
dimensions of its respective projective first and second velocity
projections by \(n_{1,i},n_{2,i}\). Choose \(k\) additional distinct
labels carrying singleton directions with nonzero projective
first velocity. If \(k>0\), require \(f\le a-2\) and
\(f+2(k-1)<b\); if \(k=0\), require only \(f\le a\).
The marked-axis arguments below follow from \(r-1\ge\max(a,b)\)
and, if \(k>0\), \(r-k+1\ge b\); the existing FORTYEIGHT bound
\(N=r-f-k\ge b\) suffices and remains available downstream.
Assume the full/singleton choices live on the corresponding
equivariant vector or Grassmann bundles at their prescribed
labels, not as arbitrary asymmetric postselections.

If all named planes and velocities are first lifted to the
ordinary tangents in \(A\otimes B\), their total span modulo only
the selected radials has dimension at least
\[
 B_{\rm sel}
   = k+\sum_{i\ {\rm full}}m_i
       -\min\left\{\sum_i(n_{1,i}+f-a)_+,\,
                    \sum_i(n_{2,i}+f-b)_+\right\}.
\tag{S}
\]
In particular there is no loss when \(n_{2,i}\le b-f\) for all
full labels (or both sides interchanged with no singletons).
This covers FORTYEIGHT's \(f=a-2,k=\lceil k_*a\rceil,m_i=m\le b-a\)
with slack two in the second-axis projection gate. It also yields
the uniform variant \(m_i=\min(m,b-f)\), or a larger choice when
the actual projective second ranks are smaller than m.

**Generic rank opens.** When only a specified subset of auxiliary
choices has been made, the remaining marked labels are permutable
on an irreducible bundle dominating generic marked configurations.
At any geometric quotient fixed by those choices, all same-size
subsets of the remaining projected label marks have the same
generic rank. If they collectively span the quotient, the common
rank for an \(e\)-subset is \(\min(e,\dim\mathrm{quotient})\).
For a chosen mark alone, fix its plane and project by its own
mark plus its velocity projection to apply this fact. For
singleton j's \(x_j,v_j\), fix only j's tangent choice; the
\(f\) full first marks remain independent modulo
\(\langle x_j,v_j\rangle\). Thus \(x_j,v_j\) are independent
modulo the full first-mark span. For singleton j's \(y_j\), fix
only the other \(k-1\) singleton choices; their second marks
and velocities span at most \(2(k-1)\). In its quotient the
full second marks and \(y_j\) are independent. Thus \(y_j\)
lies outside the span of those other singleton marks/velocities
and the full second marks. The forgetful pullbacks of these
finitely many nonempty rank opens intersect on the common
irreducible choice space. No marked vector is assumed independent
from a contact plane chosen after looking at that vector.

**Linear relation.** In a relation modulo selected radials,
first divide the first space by the full first marks.
For a singleton j, choose a second functional killing the full
second marks and all other singleton second marks/velocities,
not \(y_j\). This kills all full terms (including their arbitrary
first velocities), all other singleton tangent and radial terms,
and leaves on the first side a relation in the two independent
vectors \(x_j,v_j\). Both j's tangent coefficient and radial
coefficient are zero. Repeat for every singleton; they cause
no rank loss.

For the residual full relation, project by the full second-mark
span. Independent full first marks force each projective second
velocity \(u_i\) into the space spanned by other full second
marks modulo \(y_i\). The generic rank fact above gives its
intersection with the \(n_{2,i}\)-space dimension precisely
\((n_{2,i}+f-b)_+\): the other \(f-1\) marks have rank
\(\min(f-1,b-1-n_{2,i})\) in the latter quotient. Recording the
projective \(u_i\)'s is injective on the relation kernel. Indeed
if all are zero, absorb radial contributions, and independent
full second marks force every first velocity to be radial too.
With the axes interchanged on the full relation one obtains the
other bound in (S). The loss bound uses only separate generic
rank facts, not a claim that both sets of projections are jointly
generic. This proves (S).

## Genuine outside relation code and its cost

Let \(S\subset V\) have dimension \(H\) and contain all selected
projected directions; let \(Z=S^\perp\) in the annihilator of
all radials and \(Z_i=Z\cap T_{i,\mathrm{aff}}^\perp\), where
\(T_{i,\mathrm{aff}}\) is the actual affine pair tangent. Write
\(w_i=\operatorname{codim}_Z Z_i\) (common \(w\) in the equidimensional
FORTYEIGHT flag). Fix \(\rho\ge1\) with \(H+\rho\le B_{\rm sel}\).
From a named basis of the selected directions retain an independent
subset modulo selected radials of size at least \(H+\rho\).
Their rank in \(V\) is some \(h\le H\); retain an image basis and
\(\rho\) additional lifts. The retained subsets are fixed on a
nonempty generic rank open, and their index labels do not change
under permutations of outside labels. For a scalar relation basis,
\[
  \sum_{\ell} A_{\ell e}X_\ell
       =\sum_j C_{je}R_j,\qquad 1\le e\le\rho .
\]
The outside matrix \(C\) has rank \(\rho\): a nonzero relation
dying there would give a dependence among the retained lifts
modulo the selected radials. Its row list is full spark, because
rank of its rows is independent of the relation-basis choice,
and the irreducible generic choice space has the full outside
permutation symmetry. The open demanding that one fixed
\(\rho\)-row minor be nonzero transfers to every set of \(\rho\)
rows; their finite intersection is nonempty. This proves only
full spark, not independent genericity of the actual coefficients.

For \(F:\mathbb C^\rho\to Z\), write
\(A^{(i)}=\langle A_{\ell\bullet}:\ell\text{ sits at owner }i\rangle\).
Require \(F(A^{(i)})\subset Z_i\). These are linear conditions of
combined codimension *at most*
\[
             P_{\rm grouped}=\sum_i w_i\dim A^{(i)} .
\tag{C}
\]
Indeed each owner imposes the zero composition
\(A^{(i)}\to\mathbb C^\rho\to Z/Z_i\); no independence across owners
is asserted. In particular at uniform w, (C) is at most
\((h+\rho)w\le(H+\rho)w\). Charging all selected labels' rows instead
of the \(h+\rho\) retained lifts is not needed.

For completeness the MOVING_RADIAL correction can be checked
on a single fixed tensor equation. Summing the scalar relations
tensored by the corresponding \(F(e)\) gives
\[
 \sum_\ell F(A_{\ell\bullet})\otimes X_\ell
     =\sum_j F(C_{j\bullet})\otimes R_j .
\]
Move only the two factors at one outside label \(j\), with arbitrary
tangent velocity, on the generic parameter family. The derivative
\(\dot Z:Z\to(A\otimes B)^*/Z\) is well-defined; its values pair
with all \(X_\ell,R_i\) because they annihilate \(Z\). Apply
\(\dot Z\) to the first factor of the **fixed** displayed relation
at the original point and contract. Each left term is zero:
the corresponding form can locally be extended in its
constant-rank \(Z_{i(\ell)}\), which always kills the *fixed actual*
affine tangent of its owner. For each right term a local extension
in \(Z\) annihilates its moving radial, giving derivative value
\(-F(C_{i\bullet})(\dot R_i)\). Only label j moves.
Thus its \(F(C_{j\bullet})\) also kills the two genuine pair tangent
arms and belongs to \(Z_j\). No relation, pivot basis, or contact
direction needs to be differentiated. The parameter family
dominates generic pair data, so arbitrary outside pair velocities
are available at a submersion point.

Dualize in the pairing of \(\operatorname{Hom}(\mathbb C^\rho,Z)\)
with \(\mathbb C^\rho\otimes(V/S)\). If \(\alpha_j=C_{j\bullet}\)
and \(\bar U_j\) is the mark's projected pure second arm in \(V/S\),
the kernel of the linear imposed conditions annihilates all
\(\alpha_j\otimes\bar U_j\) for outside labels. Hence
\[
 \dim\sum_{j\ {\rm outside}}\alpha_j\otimes\bar U_j
       \ \le\ P_{\rm grouped}\ \le\ (H+\rho)w
\]
in the uniform case. This is the actual mixed FORTYEIGHT necessary
inequality, with optional projection/cost refinements (S),(C).
It neither changes the existing numeric coverage nor claims
that the clipped-projection improvements have been exploited
in an endpoint box or Lean implementation.

Fixed sources read at b79ecd40: 2026-12-16/fortyeight-and-hall-windows/FORTYEIGHT.md
§2; 2026-12-17/PaperProofFromH3-LargeAxis/Main/MIXED-SELECTION-AND-CUTS.ja.md
§§1–2; 2026-12-16/five-rows-and-third-width/TORUS.md §1;
2026-12-16/fixed-axis-and-finite-exception-reduction/OLD_CODE_GROWTH.md
§1; 2026-12-15/first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md.
