# Allocation interfaces for the high-layer width proof

This file distinguishes the inherited finite packing lemmas from the
actual-rank argument in HIGH_WIDTH.md. No claim that a matching or
integer budget by itself proves H3 is made. We use the following pinned
paper constructions (the source hashes are recorded in PAPER_INPUTS).

## Short low-residual branch

Here \(Y<W\) and \(L\le2(W+Y)\), so
\(J=L-Y>W>Y,\ q=1,\ R=Y,\ G=J-R\le2W\).
With \(u=(cJ-\sigma)/L\), the allocation gives one private donor
to \(m=\lceil uR/J\rceil\) of the low groups, none to the others.
There are \(p=u+m\le c\) templates. The ordinary demands are
\(W+Y\) and \(2W-G\); the parity adjustment, free units, two-piece
packing and bounded-incidence proof are NEGATIVE_BEYOND §§1–3
with the \(s\ge8\) count of FORTYEIGHT §1.1. The latter bound
is independent of the aspect and first-axis assumptions:
with tiny lists and \(R\ge16\) at most seven complements and then
at most three tiling templates if at least three complements arrived,
otherwise four tiling templates. With \(R<16\) the starting length
is at most \(W+16\), and each free unit or complement uses at
least two; at most nine such allocations while the remainder
stays \(\ge W-2\), or ten before its last small piece.
This is the 12-template bound including free units. A receiver
with a private donor meets at most six (if tiny lists are present
its initial private-demand list is \(\le W\) after parity
adjustment, so any positive complement reduces its remainder
to \(\le W-2\)). Since \(u>J-2>48\), assigning the bridge units
greedily avoids both endpoints' ordinary templates:
\(p-B\ge u/2>24\) for \(B\) bridges. The actual source matching
exists because the maximum forbidden degrees sum to at most
\(10+2\cdot12+1<c\). This supplies the fixed-label count used in
the one-private-lift argument. We do not invoke the headline
\(s\ge30\) theorem outside its range.

## Long low-residual branch

Take \(K=L/15+1\) and \(v=\lceil cY/L\rceil\).
For \(15\le Y<W\) the MULTICAST one-exception allocation
gives sizes \(\lfloor L/Y\rfloor\) or \(\lfloor L/Y\rfloor+1\)
where necessary. The even increments (with the last increment
possibly odd) fit since
\((\lfloor L/Y\rfloor-1)(Y-1)>2W(Y-1)/Y>W\).
The number of active clusters is \(v>Y\ge15\).

For \(1\le Y\le14\) use the SMALL_Y concentration of residual
budgets \(L,\dots,L,b_v\) totaling \(cY\), into full residuals
\(\kappa\) and one possible remainder each. Unused owners
are inactive singletons with residual zero. The total remainder
\(P<c(Y+1)/3\): full budgets have remainder \(<L/3\) since
\(L>2\kappa\), and the last remainder is \(\le b_v/3+2\kappa/3\).
Also \(v/c<(Y+1)/L=:v_0\). At most \((cY-P)/\kappa+v\)
owners are active. After the parity adjustment per shared edge,
a shortfall chain can use a new inactive singleton per template:
the new shortfall decreases by at least \(\rho\) at each step,
where \(\rho=Y,2,Y-1\) for even \(Y\), \(Y=1\), and odd \(Y\ge3\),
respectively. In the even case use only size \(W\) templates,
for \(Y=1\) size \(W-2\), and otherwise either. This gives at most
\(P/\rho+v\) chain templates/owners.
All the needed inequalities of FORTYEIGHT §1.2 have large slack:
\(v_0<1/50,\ Y/\kappa<1/25,\ (Y+1)/(3\rho)\le2/3\), so
\[
 Y/\kappa+2v_0+(1/\rho-1/\kappa)(Y+1)/3
       +\mathbf1_{Y\ {\rm even}}v_0/2<1 .
\]
Thus there are enough unused inactive owners, and in the even
case at least the \(B\) extra untouched ones and the needed full
templates (\(B\le v/2\)). For odd \(Y\), every inactive owner
has an odd demand before pairing and
\(B/c\ge(1-Y/\kappa-v_0)/2>4/c\). In the case \(Y=1\) this same
lower bound is greater than \(1/3+v_0\), supplying the short
templates. The SMALL_Y final tiling, endpoint Hall matching
(even: untouched inactive lists first; odd: each endpoint touches
at most four ordinary templates), and MULTICAST clean source
matching now apply. The resulting ordinary incident list at one
owner has at most \(5s\) labels, each cluster has at most \(K\)
owners, and
\(r-N\le(2K+5)s+4\). All scalar/rank consequences are checked in
HIGH_WIDTH rather than imported from an all-\(s\) extrapolation.

## Large residual

Split \(v=\lceil cY/L\rceil\) exceptions into groups of
\(M=s-9\) and at most one smaller nonempty group. If the smaller
group exists and upper sizes are needed, give it its upper size
first. This is the FREE_M argument: for full groups,
\(ML/Y\ge Y/W+2\) makes \(mL\bmod Y\le(\lfloor mL/Y\rfloor-1)W\)
with \(m=M\); at upper size no residue restriction is needed.
If the sum of the lower sizes is at least \(c\), take sizes
not larger than those lower sizes, and \(P_i=W\). Otherwise
use lower and upper sizes to exhaust \(c\).
For \(h=\lfloor mL/Y\rfloor,A=mL-hY\), the lower-size ordinary
budget is \(hW-A\ge W\) and the upper one is
\((h+1)W+Y-A\). At lower size distribute \(W\)'s and at most one
increment \(<W\le Y\); at upper size give \(W\) to all but one
owner, that one receiving \(W+Y-A\). This gives the exact
residual and parity properties stated in HIGH_WIDTH §1.
None of this requires the old upper cap \(s-20\), or
\(M\le\lfloor s/2\rfloor\); those caps in the source papers
were used in their geometric estimates, replaced here.

For the common assignment use MULTICAST §2. A positive adjusted
ordinary list has length at least \(W\), and there is one in each
cluster. Put short templates at the first starts in the initial
clusters as needed. Each template touches at most two owner
lists and any cluster meets at most one short starting there,
plus one entering from the previous cluster. Thus a cluster
meets at most \(K+Y/W+4\) templates, and any individual owner's
list uses at most \(2+(P_i+5)/W\) templates (discard the two
boundary tiles and allow four units of discounts from the
short ones). In particular no source label feeds three owners.
For \(B\ge3\), any proper collection of template types has
at least \(2B-2\) allowed endpoints, because any one template
touches at most two endpoint owner clusters. All template types
collectively allow all endpoints, as each cluster meets at most
two short templates. This gives the two-copy Hall test.
With \(B=1,2\), put four endpoint-free clusters first; the same
placement avoids the endpoint clusters. For source matching,
a template excludes at most \(6K\) source owners, and a source is
forbidden on at most \(2(K+Y/W+4)+1\) templates. HIGH_WIDTH
shows their sum below \(c\). A template paired with a bridge
does not feed either of its two endpoint clusters. Thus the
named-source count before exterior evaluations is
\(r-N\le(2K+Y/W+4)s+m+3\). Bridge normalizations, actual
specified cells and the exterior kernel proof use precisely
these source properties and no cross-cluster rank assumption.

**Dependencies retained.** The generic paired-coordinate/radial
dimension argument, two-piece genuine template realization,
and the finite open intersection with the original pair list
are as in 6c6971e WIDTH_GEOMETRY; they are explicitly connected
in HIGH_WIDTH. The packet uses none of the contact obstruction,
stationary Fourier or product-degree tests from FORTYEIGHT
§§2–4. It does not assert any interval not selected by the
width criterion. No Lean validation was performed.
