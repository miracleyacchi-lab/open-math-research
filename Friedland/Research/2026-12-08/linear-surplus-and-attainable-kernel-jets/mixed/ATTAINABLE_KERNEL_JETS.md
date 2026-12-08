# Attainable kernels, receiver jets, and actual shared-factor completion

2026-12-08 JST. Paper mathematics with exact finite-field controls. This
continues the frozen actual mixed-arm route. It proves reusable transfer
criteria and two symbolic families of actual shared-factor witnesses. It
does **not** close an unresolved Friedland format, and makes no historical
novelty claim. The unresolved issue is simultaneous receiver separation for
several active groups at the arbitrary odd critical budget.

## 1. Fixed notation and the limitation of the previous universal test

Let the first space be a direct sum of groups A_G. The actual parameter
space X consists of the prescribed own first vectors and the **same**
long-factor records (y_i,z_i) for all groups. For each G, write

    C_G(x): E_G -> F_G,       W_G(x)=ker C_G(x).

Here E_G=A_G^* tensor B^* tensor C^*, and C_G includes the first-only
equations at every mark and the two own long-arm equations at each own
mark. At a mixed mark with long pair (y_*,z_*), its actual contraction is

    M_G(x,h_G) F = (F(h_G,-,z_*), F(h_G,y_*,-))

in H=(B/<y_*>)^* direct-sum (C/<z_*>)^*. We work on a long-factor chart
where H is fixed. The common radial value is zero on W_G, so these are the
original mixed arms, not freely chosen receiver matrices.

The frozen universal-pair theorem tested every subspace of dimension at
most d inside the entire special W_G(x_0). This is sufficient, but it can
fail because of directions which no nearby generic kernel approaches.
The following distinction is also essential: an inactive group has
generic kernel dimension zero, while its special kernel may be nonzero.
No condition on its entire special kernel should be silently imposed.

## 2. A single attainable kernel is enough for an existence proof

Let U be a nonempty open subset of X on which every C_G has its generic
rank, and put d_G=dim W_G on U. Let

    Gamma = closure{(x,(W_G(x))_G): x in U}

inside X times product_G Gr(d_G,E_G). This is the graph closure for the
**actual common-factor family**. It is irreducible when X is irreducible.
A tuple (K_G)_G in the fiber Gamma_(x_0) is an attainable limiting tuple.
For d_G=0 its Grassmannian is a point and K_G=0, even if W_G(x_0) jumps.

**Theorem 1 (one attainable tuple).** Suppose (x_0,(K_G)) belongs to Gamma
and there is a tuple of actual mixed first components h_G for which

    direct-sum_G K_G -> H,       (v_G) -> sum_G M_G(x_0,h_G)v_G

is injective. Then an actual tuple in U admits an injective joint mixed
map. In particular a nonzero original tangent determinant exists whenever
the local constraints and this mixed map account for the complete tangent
system.

**Proof.** On the product Grassmannian the K_G are fibers of the
tautological bundles. The restricted joint map is regular, and full column
rank is open. Its full-rank open in Gamma contains the assumed point and
therefore intersects the dense graph over U. At that intersection the
tautological subspaces are the original W_G(x). The mixed components can
be held fixed at the specified h_G. QED.

One attainable tuple suffices. Requiring that **every** attainable tuple
over x_0 work is a stronger condition useful for an open neighborhood of
x_0; requiring every abstract d_G-plane in W_G(x_0) is stronger still.
For existence, neither stronger universal quantifier is necessary.
It is not legitimate, however, to select an arbitrary favorable plane in
W_G(x_0) and call it attainable. Attainability needs its own proof.

### Actual arcs supply the attainability proof

Let R=C[[tau]], K=C((tau)), and let x(tau) be an actual factor arc whose
generic point lies in U. For every group define the saturated kernel

    L_G = ker(C_G(tau): E_G tensor R -> F_G tensor R).

The quotient (E_G tensor R)/L_G embeds into F_G tensor R and is torsion
free. Over the discrete valuation ring R, L_G is therefore a direct
summand and is free of rank d_G. Reduction modulo tau gives a d_G-plane
K_G contained in ker C_G(0). This tuple belongs to Gamma_(x(0)), since
L_G is the extension of the generic kernel to the Grassmannian. These
are saturated kernels; substituting tau=0 into C and taking its entire
kernel is generally wrong.

## 3. Effective first obstructions and finite jets

Write C(tau)=C_0+tau C_1+... and choose any quotient map
pi:F -> F/im C_0. Put

    K^(1) = {v in ker C_0 : pi C_1 v=0}.                 (1)

**Proposition 2 (first obstruction).** Every attainable limiting kernel
along this arc is contained in K^(1). If dim K^(1) equals the generic
kernel dimension, equality holds. Consequently, injectivity of the
actual special mixed map on the direct sum of the active K_G^(1),
together with generic vanishing of inactive kernels along the arc,
implies an actual shared-factor witness.

**Proof.** For a lift v(tau)=v_0+tau v_1+... in L, the first two
coefficients of C(tau)v(tau)=0 are

    C_0 v_0=0,          C_0 v_1+C_1 v_0=0.

Taking the second equation modulo im C_0 proves (1). The limiting kernel
has its generic dimension, so equal dimensions imply equality. Apply
Theorem 1 to these actual limiting subspaces, including K_G=0 for every
inactive group. QED.

The matrix pi C_1 is not freely chosen. Both C_0 and C_1 are computed by
differentiating the same actual rank-one factors. Replacing it by an
independent matrix would lose the asserted application.

For an effective raw test choose a matrix L_0 with ker L_0=im C_0 and use

    C_flat = vertical_stack(C_0, L_0 C_1).

Then ker C_flat=K^(1). The previous raw J_d construction can be used with
this actual C_flat and with actual maps from the other limiting groups.
This tests the jet-restricted source, rather than all of ker C_0. As
before, common entries must be repeated literally. The pair coefficient
criterion is not altered; only the correctly justified source changes.

### Higher obstructions

Higher coefficients can be obtained by eliminating a constant full-rank
minor of C_0, dividing the resulting Schur complement by tau, and
repeating. These operations use invertible matrices over R and division
only of rows divisible by tau. They recover the saturated kernel L.
Equivalently, a candidate leading coefficient must admit compatible lifts
through all equations

    sum_(i=0)^j C_i v_(j-i)=0.

Checking one finite truncation is only a necessary condition unless its
resulting candidate space already has the known generic dimension, or
unless a full-rank certificate for the desired augmented matrix is
obtained. This avoids an unjustified passage from finite jets to a formal
solution.

## 4. Receiver jets are sometimes necessary even after saturation

Let B_G(tau) be an R-basis of L_G. Thus its columns give genuine
saturated kernel vectors and its reduction has rank d_G. Choose the
actual mixed first components, possibly regularly depending on tau. Let

    A(tau) = [ M_G(tau) B_G(tau) ]_G.

**Theorem 3 (weighted receiver criterion).** Suppose there is a matrix
Q(tau) over K, invertible over K, for which Q(tau)A(tau) is regular at
tau=0 and has full column rank there. Then the actual joint mixed map is
injective over K and an actual complex factor point with this property
exists. For polynomial or rational factor arcs, such a point is obtained
at some actual nonzero value of tau. A useful special case is
Q=diag(tau^(-w_j)) for nonnegative integer row weights w_j.

**Proof.** A nonzero full minor at zero is a nonzero power series, hence
the regularized matrix has full column rank over K. Multiplication by Q
does not change rank over K. Injection on the kernels over K implies full
column rank of the original block matrix consisting of all C_G equations
and the actual joint mixed rows. Some regular maximal minor on the actual
factor chart therefore has a nonzero formal pullback, so it is not the
zero regular function and is nonzero at an actual complex factor point.
For polynomial or rational factor arcs, the pulled-back original block
matrix has a nonzero rational minor in tau.
Clearing its denominators produces a nonzero polynomial and a nonempty
open of actual nonzero parameter values. This argument also works when
the chosen saturated bases have formal power-series coefficients. For a
general nonconvergent formal factor arc no numerical evaluation of the
arc is asserted. QED.

This theorem does not require the ordinary special map to inject the
limiting kernel. A direction may first become visible at order tau, and
a receiver row divided by tau records that first nonzero observation.
The permitted division is an algebraic rank argument for tau != 0; it
does not assert that a divided row was an original tangent at tau=0.

For several active groups, it suffices that their regularized limiting
images are individually injective and lie in disjoint specified receiver
subspaces. More generally, the **joint** limiting matrix must be full
rank. Separate injections and a dimension inequality do not prove this.
The same Q must be applied to the actual common receiver, and every
B_G must arise from the same common factor arc. This is the remaining
relative-position obligation in a general odd-format application.

### The coefficient test can be applied after actual jet regularization

For one active pair group choose its saturated basis B_P(tau), of rank d,
and saturated bases for all other active groups. Suppose a single Q(tau)
regularizes both actual pair coefficient maps and the other joint map:

    P_i^eff = [Q(tau) M_i(tau) B_P(tau)]_(tau=0),
    R^eff   = [Q(tau) M_other(tau) B_other(tau)]_(tau=0).

The existing coefficient test applied to P_0^eff+lambda P_1^eff modulo
im R^eff is sufficient: R^eff must be injective and its actual raw
coefficient block of degree d-1 must be injective. The frozen universal
pair theorem then supplies a lambda for which the **joint** regularized
limit is injective, and Theorem 3 returns to the original actual family.
The receiver and source dimensions retain their original budget
d+dim(other active kernels)<=dim H. The effective coefficients are
derived from the single actual arc; they cannot be chosen independently.

## 5. Finite-jet completion makes inactive groups vanish

**Lemma 4 (higher-tail completion).** Let x^0(tau) be a polynomial arc in
an affine actual-factor chart. Suppose a selected actual active augmented
matrix has a square full-column minor

    Delta(x^0(tau)) = c tau^v + higher powers,       c != 0.

Suppose each inactive group's zero-kernel locus is a nonempty open of the
same factor chart. Allow independent coefficient vectors a in every
factor coordinate needed to meet these opens, and set

    x(tau,a)=x^0(tau)+tau^N a,             N>v.

If the evaluation map a -> x(1,a) is dominant onto X, some choice of a
makes all inactive kernels zero generically along the arc, while Delta
retains its coefficient c tau^v. More generally it suffices that the
inverse image of each inactive zero-kernel open is nonempty.

**Proof.** Polynomial evaluation gives
Delta(x(tau,a))-Delta(x^0(tau)) divisible by tau^N. Thus the nonzero leading
coefficient is preserved for every a. A defining nonzero maximal minor
for each inactive zero-kernel open pulls back at tau=1 to a nonzero
polynomial in a by dominance, or by the stated weaker hypothesis. Their
product is nonzero because the affine coefficient space is irreducible.
Choose a off its
zero set. Each inactive minor is then a nonzero polynomial in tau, so all
inactive kernels vanish over C(tau). The leading active minor is still
nonzero. QED.

For merely retaining nonvanishing, as opposed to retaining a particular
leading coefficient, an arbitrary higher-tail order also works whenever
the active nonvanishing polynomial is nonzero at a=0 and the relevant
inactive polynomials pull back nontrivially. The stronger N>v version is
convenient because it keeps the certified active jet unchanged.

This is precisely where special inactive kernels may jump and disappear.
Their special dimension is not charged to the receiver budget. The
lemma does require actual generic vanishing of each inactive group; it
cannot be applied to an active group by calling it inactive.

## 6. An infinite actual family detected by first source jets

Let m>=4 be even, t=m-2, p=m-1, q=m, and take A_1=A_2=C^2. The common
long spaces are B=C=C^m. In A_1 choose t own points

    x_i=(1,lambda_i),       y_i=z_i=e_i,       1<=i<=t,

where all lambda_i are distinct and nonzero. Put
w_i=(-lambda_i,1), a fixed generator of the annihilator of x_i. Let the
mixed point have long pair (e_p,e_q) and A_1 component h=(1,0).

Assign all the following outside points to A_2:

* three core pairs (e_p,e_p), (e_q,e_p), (e_q,e_q);
* for j=1,...,t/2, pairs (e_q,e_(2j-1)+tau e_(2j));
* for j=1,...,t/2, pairs (e_(2j-1)+tau e_(2j),e_p).

There are m+1 A_2 own marks and one mixed mark, hence r=2m. Own A_2 first
vectors may be arbitrary initially. The pair A_1's exact generic local
dimension is d=2m-4: with E=m+2 first-only outside marks, the frozen exact
pair formula gives 2m^2-2mt-2E=2m-4.

The A_1 own constraints make the marked t by t square zero. Each
remaining strip cell has direction w_i, and the unmarked 2 by 2 core has
two free first components per cell. The mixed first-only mark and the
three core marks kill that whole core. Write a_i for the row-q strip and
b_i for the column-p strip. Each row probe imposes

    a_(2j-1) w_(2j-1) + tau a_(2j) w_(2j)=0,

and each column probe imposes the analogous equation for b. Since the
two w's are independent, both scalar coefficients vanish for tau!=0.
The first obstruction at zero already kills the second coefficient:
a first-order change of the first coefficient lies along w_(2j-1) and
cannot cancel a nonzero multiple of w_(2j).

The saturated limiting kernel therefore consists exactly of the 2t
visible strip cells

    (i,q) and (p,i),       1<=i<=t,

one line w_i at each. Its mixed map at h=(1,0) is diagonal with nonzero
entries -lambda_i, each twice. Thus Proposition 2 applies, and its mixed
determinant is, up to sign, product_i lambda_i^2.

At tau=0 the actual A_1 special kernel has dimension 3t. Its t extra
strip directions lie off the mixed star and are killed by **every**
mixed A_1 component. The old special J_d therefore fails for every d>=1.
This is an actual rank-one factor family, not an abstract pencil example.

A_2 has m+1 own marks. The generic conormal for m full pair tangents is
zero: choose m distinct slopes and long pairs (e_i,e_i); all marked
diagonal and off-diagonal cells vanish. The extra point cannot undo this.
Consequently its zero-kernel locus is nonempty open. Add sufficiently
high-order free tails to these same A_2 factor records and apply Lemma 4.
The active first source jets are unchanged, while the A_2 generic kernel
is zero. The original joint map is thereby injective on actual shared
factors. For m>=6 the special A_2 kernel is nonzero: cells between two
different even indices have no own incident row or column and were not
sampled by a first-only mark. This explicitly realizes an inactive jump.

This family is one point above the A=4 critical count. Its purpose is to
validate the stronger attainable-kernel transfer in a symbolic family;
it is not new Friedland coverage.

## 7. A tight-count actual family requiring receiver jets

Keep m,t,p,q, the A_1 own points, and the mixed mark as above. Put h=t/2.
Now assign the following m outside marks to A_2:

1. the core pair (e_q,e_p);
2. the row pair (e_q,e_q+tau e_1), followed by
   (e_q,e_3+tau e_4), ..., (e_q,e_(t-1)+tau e_t);
3. the column pair (e_p+tau e_2,e_p), followed by
   (e_3+tau e_4,e_p), ..., (e_(t-1)+tau e_t,e_p);
4. the cross pair (e_q+tau e_1,e_2+tau e_p).

Empty lists in the middle are omitted at m=4. The count is
1+h+h+1=t+2=m. Including t own A_1 marks and the mixed mark gives

    r=2m-1=ceil(4m^2/(2m+2)).

The expected local dimensions are (d_1,d_2)=(2m-2,0). Indeed A_2 has m
own marks, and the exact pair formula gives
2m^2-2mt-2(m+1)=2m-2 for A_1. All pairs at tau=0 are coordinate pairs.

### Literal A_1 kernel computation

Let u_i and v_i be the scalar visible strip coefficients at (i,q) and
(p,i); let a_i and b_i be the off-star coefficients at (q,i) and (i,p).
Write U=F(p,p), V=F(q,p), W=F(q,q), each in A_1^*. The mixed first-only
equation is F(p,q)=0. The outside equations are exactly

    V=0,
    W+tau a_1 w_1=0,
    a_(2j-1) w_(2j-1)+tau a_(2j) w_(2j)=0   (2<=j<=h),
    U+tau b_2 w_2=0,
    b_(2j-1) w_(2j-1)+tau b_(2j) w_(2j)=0   (2<=j<=h),
    a_2 w_2+tau V+tau^2 b_1 w_1=0.

The marked-square term in the cross equation is zero. For tau!=0 these
equations kill a_2,b_1 and all a_i,b_i with i>=3. They leave precisely

    (u_i,v_i)_(i=1)^t, a_1, b_2,
    W=-tau a_1 w_1,       U=-tau b_2 w_2.              (2)

These 2t+2=2m-2 columns form an R-basis of the saturated active kernel.
Their reductions are independent. At h=(1,0), the mixed map on (2) is
diagonal after ordering receiver coordinates: the visible entries are
-lambda_i twice, while the two core-star coordinates are
tau lambda_1 a_1 and tau lambda_2 b_2. Hence

    det M|L = +/- tau^2 lambda_1 lambda_2
                        product_(i=1)^t lambda_i^2.   (3)

This is a genuine actual mixed determinant. The mixed receiver has exactly
d_1=2m-2 dimensions, so its source and target budgets are tight.

At tau=0, the special active kernel instead has dimension 3m-5. It has
m-1 off-star directions killed by every first component. The old J_d
cannot be injective there. The attainable limiting d_1-plane itself
contains the invisible directions a_1 and b_2, so Theorem 1 with the
ordinary special receiver also fails. Dividing exactly the two core-star
receiver rows by tau makes (3) a nonzero constant. Thus Theorem 3 applies
with two receiver weights equal to 1 and all other weights zero.

Here the first source obstruction alone has dimension d_1+1: the cross
probe's remaining b_1 coefficient first appears at order tau^2. The second
source obstruction removes b_1 and gives exactly the saturated limiting
d_1-plane. Even this correctly saturated plane has the two ordinary
receiver-kernel directions just described. Thus the source's second jet
and the receiver's first jet perform distinct jobs.

### Original augmented minor and the shared inactive group

One can see nonvanishing without a kernel basis as follows. Impose the
own tangents and the full mixed A_1 tangent first. Its corank is 2m: after
relabeling the marked column of the mixed point, it is the ordinary pair
normal form with m-1 marked positions. The outside core point removes two
coordinates. Each of the h row probes and h column probes removes two
strip coordinates with determinant tau times a nonzero difference of
slopes; this includes a mixed slope zero paired with lambda_1 or lambda_2.
The final cross removes the two leftovers with determinant tau^2 times
a nonzero difference of slopes. Therefore a selected full active
augmented minor has order

    2h+2=m

in tau and nonzero leading coefficient. All these rows are original
actual constraints. Taking free tails of order tau^(m+1) in A_2's own
factor records preserves this coefficient exactly. At tau=1 those tails
can realize any m own A_2 points, including its explicit zero-conormal
witness. Lemma 4 makes A_2 inactive generically on the same arc, and the
full original A=4 tangent family spans at its critical count.

This is not new coverage: the A=4 case was already closed. What is new in
this continuation is the explicit common-factor degeneration, the actual
determinant (3), and the demonstration that source saturation alone can
miss detection appearing in the receiver's first jet. No independent
generic receiver plane or accepted status for PR169348 is used.

## 8. Exact controls and the outstanding odd-format obligation

`verify_attainable_jets.py` constructs literal original pair conormal
matrices and mixed contractions. It checks the expected local ranks,
the special common-kernel obstructions, the first-obstruction space for
the first family, the tight family's second source obstruction, its
saturated basis and receiver-jet matrix, the valuations of selected
original augmented minors, and actual shared-factor perturbations with the second
pair inactive. It also records an explicit negative control: in the
tight family the ordinary receiver kills two saturated limiting vectors,
so the claim that saturation by itself suffices is rejected.

The useful general package is now:

* restrict special sources to proved attainable limits;
* if necessary retain the first nonzero receiver observations;
* complete inactive groups by higher-order tails on the same factors;
* prove the **joint** regularized receiver minor for all active groups.

The last item remains open at arbitrary smaller odd widths. The two
families above have a single active pair; their success does not prove
that several active groups can use the same receiver coordinates without
collision. A general odd-family application must construct the common
arc, the actual saturated kernels, and a nonzero joint leading minor
within its original rank budget. Dimension counts alone do not do this.

## Dependencies and provenance

Frozen local dependencies, read without modification:

* `round3/mixed/UNIVERSAL_PAIR_TRANSFER.md`: universal coefficient test,
  raw J_d, and corrected active-only coordinate obstruction.
* `round3/mixed/sources/ACTUAL_MIXED_RELATIVE_POSITION.md`: original actual
  shared-factor contraction and joint nonvanishing obligation.
* `round3/mixed/sources/EXACT_PAIR_RECTANGULAR.md`: exact local pair
  dimension, and its literal strip-pairing construction.
* `round3/mixed/sources/QUADRUPLE_SATELLITE_PROOF.md`: local quadruple
  range and the remaining joint mixed-arm limitation; no new quadruple
  theorem is assumed here.

The arguments above are derived here. The two actual families reuse the
frozen local strip-pairing mechanism in a controlled common-factor arc.
No archive-wide novelty claim, new literature theorem, Lean verification,
official submission, or closure of the assigned odd parent is asserted.
