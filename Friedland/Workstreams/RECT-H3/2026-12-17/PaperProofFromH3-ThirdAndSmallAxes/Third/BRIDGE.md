# THIRD finite terminal route, actual conormal to literal grid
Source 5e9c2d6, first-gap-and-widthfree-third/THIRD.md, with
its pinned contact and record inputs. This is width-free THIRD
(a≥8,E≤3b), not THIRD_GAP (c=L+3). The finite route below is only
9≤a≤b≤64, c>L, 2b<E≤3b. Low defect, eight-row POLES/BAND and
b≥65 HIGHER are separate prior nodes. Unlike LOWER34/UPPER35,
these integer tests use THIRD §3's original crossing loss,
not the stronger CROSS_COST loss.

## Integer conormal: common selected columns and the first cut

Use the actual generic right-kernel family of HIGHER §1;
ν>0 is its positive integer corank. On the same generic stratum
write C_i=Z∩K_i, dim C_i=g, S=sum J_i of dimension H,
p_Z=E−H=w+g, dim J_i=m>0 and m+j=L−w. Inputs are
the actual contact identities, in particular P=span F_i⊂Z
with P→Z/C_i onto, and the exact tangent-product upper bound
  dim sum_i(C_i⊗J_i) ≤ rm−ν−σ+(p_Z−c)H.
We show the matching lower bound gH+wm on this same actual family.

For any outside index j₀, the other third marks span the
third axis because r−1≥c in the strict format, so their F_i
span P. A choice of w of them projects to a basis of Z/C_j₀.
This is an open nonzero-minor condition; by relabeling while
fixing j₀, any prescribed subset I of w other labels has the
same generic maximum. Thus one fixed I works simultaneously
for every outside j₀, by intersecting finitely many opens on
the one irreducible actual family. Let T=span(F_i:i∈I), dim w.
Then T is complementary to every outside C_j₀.
Likewise some subset of at most H of the J_j spans S. Because
r−w≥H (r>E and w≤p_Z), a subset of r−w labels can span it.
Permutation symmetry and the same generic rank-open logic
show the actual complement of I spans S simultaneously with
the first requirements. After projection Z→Z/T, the sum of
the outside C_j⊗J_j thus maps onto (Z/T)⊗S, of dimension gH.
In its kernel the selected F_i⊗J_i give independent subspaces
of total dimension wm: F_i are linearly independent and each
belongs to its own C_i. This proves the lower bound without
any independence assumption between the different J_i.

Combining with the input upper bound yields
  (c−w)H ≤ (r−w)m−ν−σ.
Insert H=E−w−g and m=L−w−j; use rL=cE+σ. The result is
  (c−w)g ≥ (r−E−D)w+(r−w)j+ν.
Since r−E−D=(Q−1)D+σ/L>0, this implies g>0 and cut (1)
with the integer +1. Also 1≤w<L by w>0,m>0, and g≤E−L
because the K_i are the true projected tangent annihilators
of dimension E−L.

## The conditional cut and the dual record
If B=L−w≤b+1−ceil(E/(b−1)), then m≤B and the zero-loss
branch of EXACT_CONTACT_FLAG §3 applies. It gives
  (D+j)p_Z ≥ (r−E−m)w+rj+ν.
Replacing m=B−j yields
  Dp_Z ≥ (r−E−B)w+j(w+r−p_Z)+ν,
hence cut (2) since p_Z≤E<r. Using cut (2) outside that
threshold would not be justified.

For cut (3), a selected domain has L cells, and two domains
share exactly two physical cells. On the general full-domain
record the intersection of their annihilators has dimension
max(0,E−2(L−1)); the joint image of the 2(L−1) distinct cells
has maximal possible dimension. The record is dominant;
one may restrict to the finite intersection of these maximal
rank opens, while keeping the *actual* generic fibre. The
two g-planes C_i,C_j therefore meet in at most
z=min(g,max(0,E−2(L−1))). For fixed Z and selected C_i, the
private cells cost g each and every shared cell costs at least
2g−z. The k(k−1) shared cells are counted once, so cost is
at least kLg−k(k−1)z. Choosing Z and all C_i costs at most
p_Z(E−p_Z)+kgw; subtracting leaves the incidence fibre upper
bound. If B≤b−k instead use HIGHER's direct genuine contact
lifts with no discount. On the same actual fixed-pair record
the lower bound is C*=max(0,1+rw−cp_Z) from HIGHER-actual-fibre.
Comparison gives cut (3), preserving the sign of C*. A
selected record and its exclusion use exactly the same k.
The geometric upper bound and contact identities cited in the
first paragraph remain inputs; this is not a proof of them.

## Certified terminal selection and literal grid
The interval is equivalent to (r−1)L<(E+1)c and Ec≤rL.
Early gates apply to a whole interval; otherwise strip only
the consecutive upper tail of reduced denominator ≤4. If it
does not exhaust the interval, let x be the largest remaining
point. The scalar comparisons at the smaller endpoint improve
with c. For the integer gate, no smaller-c monotonicity of
the charge is assumed: apply all three inequalities at x and
enumerate (w,g) there. If none survive, the full genuine
Jacobian at x projects surjectively to each earlier c with
the same r. Rank-flag data are not projected and are not
presumed unchanged. For the rank gate, quick.cpp checks the
actual modular tangent via BAND's certified compact
elimination, not a projected contact rank or a count of roots.
Lift, or take the actual complex full minor in a geometric
branch. At the new c its integer polynomial degree is at most
2abc; evaluating on the product grid 0,…,2abc yields one fixed
choice of marks before every complex target is quantified.

independent.py enumerates c directly; verifies exact gate
precedence, the 719 reduced-tail widths, every w,g at 173
integer endings, and the exact SHA of the 2,282 rank requests.
The archived rank outputs concern 5,863 triples after projection.
It is separate from the c≤L+4 receipts and from the narrow
upper-flank ranks; no Lean or GitHub operations.
