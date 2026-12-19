# Rectangular H3 item 4: checked construction progress

The target is the exact Left to Solve rectangular H3 statement
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`.
This is not a complete proof or a submission. The earlier checkpoint
notes still apply to the shared reserve and charge terminal.

- The literal complex tangent witness is equivalent to full rank of the
  actual marked Jacobian, with marks chosen before the test tensor.
  Negating the witness gives an actual maximal-rank defective mark
  configuration and a nonzero conormal of maximal slice rank on that
  rank stratum (`CoreFanLiteralDefect293`).
- A fixed maximal-rank pivot yields one genuine Gale/conormal arc for
  each compatible first-order variation, from the literal equations;
  the relation quotient and original pair equations are retained.
  The word numerator and its first coefficient are read from that
  same arc (`CoreFanMotionGaleArc291`, `CoreFanMotionThird292`,
  `CoreFanMotionReadout293`, `CoreFanMotionRowRange294`,
  `CoreFanMotionDescent295`).
- The quotient can be produced with one fixed pivot and compatible
  first derivatives in every chart coordinate (`CoreFanMultiPivot290`).

Still missing: realize the entire joint record/contact chart on a genuine
generic defective family and use it to produce the required obstruction.
The verified maximum and the fixed-pair arcs alone do not establish
the needed joint tangent lift, nor close item 4.

The source is pinned to Lean 4.33.1 and the mathlib checkout in
research commit `d367950139538e540e52769a5f49dd9bf3ef0db7`.
See `VERIFIED-ENTRYPOINTS` and the executable replay instructions.

The literal maximal defect also holds on a nonempty polynomial open in
the full mark coordinate space; it meets every independently established
principal open there (`CoreFanLiteralRankOpen294`). The verified contact
lower-bound step constructs a single common quotient for all outside
labels once their exact quotient ranks are supplied
(`CoreFanContactCommon292`).

## Further checked results

- For the second selector row ((h=q=5)), all ten local rank gates
  and the vertex and prefix checks now assemble into one actual common
  configuration with reserved slots (`CoreFanOfficialRowOne287`). See the
  current catalog count below.
- `CoreFanMultiMarked293` verifies the horizontal chart: one family
  of literal mark products and quotients realizes the required ordinary
  graph derivatives, simultaneously.
- `CoreFanMotionSupportRank297` derives the support differential rank
  from the actual Gale variations and labelled fibre dimensions, not
  from a separately asserted numerical derivative rank.
- `CoreFanGram298` supplies a conormal equation solver invariant under
  row relabeling, with a nonempty Gram guard when the selected columns
  have a real form and a full-column-rank seed. `CoreFanProjectedKernel299`
  expresses the projected kernel by a polynomial matrix on a principal
  open. These do not yet identify all actual contact and reserve data
  with a single defective chart.

## Current catalog and exact geometry checks

**30 of 76 local gates** have passed strict Lean and independent kernel.
This includes receipt 20 from the third selector row and the separately
[archived receipt 63](./RECEIPT-63.md). The third row and item 4 remain open.

- `CoreFanRawGram299` connects the invariant Gram chart to the literal
  Jacobian kernel and selects its maximal conormal slice rank on a
  nonempty compatible chart open.
- `CoreFanLiteralBorder300` and `CoreFanLiteralLowPreimage301`
  encode the actual marked contact equations and their second-factor
  projection. The fixed-pair path modules now identify the same
  bordered test in the third-axis quotient and the labelled Gale
  coordinates (`CoreFanMotionThirdSpan305` and its imports).
- `CoreFanRecordAligned304` eliminates a separate algebraic density
  premise when the full rational record Jacobian is onto at one regular
  seed. This is not a proof that the true joint record has such a seed.
- `CoreFanReserveFrame301` realizes the exact reserved-slot equations
  using a fixed complement, which is the identity frame at the coordinate
  seed. It also checks the scalar partial derivative on those slots.

Still needed: simultaneous realization of the full marked record with
the required actual contact ranks, followed by the obstruction and
official bounded-grid conclusion. This is not a complete H3 proof.

The verified literal contact sum is expressed as one exact projected
kernel, including the original radial directions (`CoreFanLiteralContactSum302`).

The common contact space itself is now one verified polynomial projected
kernel. It contains exactly the contact images and original radial
directions used by the construction (`CoreFanLiteralContactSum302`).

`CoreFanLiteralLowCommon306` was also independently checked in this checkpoint.

## Next checked checkpoint

**32 of 76 exact local rank gates** are now verified, including new
receipts 21 and 31 from the third selector row. Supersedes the earlier
30/76 snapshot above. This does not close that row or item 4.

- `CoreFanRawWord307` builds an actual conormal word with all original
  mark coordinates and free conormal coefficients in one polynomial
  parameter space. On the nonzero Gram guard it annihilates the
  literal three-arm marked Jacobian.
- `CoreFanContactExtended308` reads the original bordered contact
  operators on this enlarged source space and provides a polynomial
  test for the actual contact sum including radial directions.
- `CoreFanLiteralLowRelabel307` checks that literal mark relabeling
  transports the contact preimage when the conormal word is invariant.
  `CoreFanLowTransverseExtra308` supports dependent row sizes and extra
  conormal coordinates, without treating the projected spaces as
  independently sampled.
- `CoreFanMotionJointRank306` and `CoreFanMotionJointArc307`
  give one principal open controlling both ordinary border rank and
  projected kernel rank, and pull that same guard back along a path.
- `CoreFanReserveOpen305` shows the private frames for all reserved
  rows are invertible on one principal open using the fixed literal
  coordinates, with a common explicit identity-frame witness.

The outstanding proof still needs to put the full record, the
necessary contact bounds, and the reserve realization on the same
defective family. No claim of an unconditional proof or submission.

## Latest checked connections

**33/76 exact local rank gates** are independently verified, including
receipt 30. The third selector row has 6 of its 14 checked local gates.

- `CoreFanReserveLiteral310` constructs actual rank-one factors for the
  augmented configuration from a fixed original quotient and marks and
  fixed admissible slot coordinates. It verifies that the new products
  span the enlarged quotient kernel and that the literal scalar entries
  are exactly the prescribed slot equations.
- `CoreFanLowTransverseRaw312` proves simultaneous second-factor
  transversality on the same labelled Gram conormal chart, provided the
  literal low-case dimension bound holds on its good open. The raw word
  permutation identity is discharged in `CoreFanRawWordRelabel308`.
- `CoreFanMotionJointZ308` uses one rank guard on a fixed-pair path and
  produces actual contact flag derivatives along that path.

What is not proved: the preceding reserve construction and the low-case
dimension hypothesis have not been established together on a generic
defective family of the exact statement, and the charged obstruction
and final conclusion are still open.

## Checked joint configuration and maximal conormal

**34/76 exact local rank gates** are checked, including receipt 23.
The third selector row has 7 of its 14 local gates verified.

- `CoreFanJointSource311` realizes the original marks, their quotient, and
  the reserved products on the very same multivariate source, with the
  graph readout and prescribed scalar slot readout. Its common open
  ensures the required core, prefix and reserve conditions.
- `CoreFanDefectSlice315` selects an actual globally maximal conormal
  slice rank on the same fixed Gram family under the hypothetical
  failure, rather than limiting the maximization to an unrelated
  auxiliary family or to exceptional fixed marks.
- `CoreFanMotionRationalFree315` transfers the joint rank guard along
  recovered rational Gram coordinates. `CoreFanMotionThirdPivot316`
  checks the rational third quotient using a fixed complement.
- `CoreFanLowAssemble314` reduces the low-branch second-factor dimension
  assumption to the physical contact dimension in the radial quotient
  and the cost of a single radial line. `CoreFanGenericRadial313` provides
  its exact off-axis determinant-one witness.

The existence of a compatible common source for core record dominance
and all actual contact/flag hypotheses is not yet proved. The full
charged obstruction and final rectangular H3 statement remain open.

## Latest exact gates and low-contact branch

**37/76 exact local rank gates** have passed. Newly stored here are
22 and the two [checked source archives for 24 and 28](./RECEIPTS-24-28.md).
The third selector row has 10 of 14 checked local gates.

`CoreFanLowPhysical319` proves simultaneous second-factor
transversality on the actual Gram family in the rectangular range
from the actual low-width hypothesis. The bound of one on the radial
intersection is verified for all labels on one open, rather than
assumed. The normalized third quotient with arbitrary permitted Gale
variation is verified in `CoreFanMotionThirdGraph317`.

The width hypothesis still has to be selected for the actual defective
branch and connected to the full joint marked record, flag motion,
and charged obstruction. This is not a proof of item 4 or a submission.

## Lean construction and checked components

The local catalog remains at the **37/76 checked** snapshot here.
This update primarily extends the proof, rather than the catalog count.

- `CoreFanJointRational320` expresses the literal graph and scalar
  record on the shared core-plus-reserve source with one denominator.
  `CoreFanIntrinsicRecord321` identifies the intrinsic graph target
  and carries the numerator through its coordinate linear map.
  `CoreFanJointPartialBlocks320` and `CoreFanJointSeedFromReadout323`
  check the rank argument from the actual ordinary partial derivatives
  and explicitly account for equality on the regular locus only.
- `CoreFanActualFlagWidth320` and `CoreFanActualContactSupport322`
  identify the actual coflag dimensions and support containment using
  the literal contact space rather than an independently chosen flag.
  `CoreFanPhysicalLowCharge321` supplies the independent physical
  cross family and surjective readout given its common-frame and
  local contact hypotheses.
- `CoreFanMotionPhysicalSeed321` and
  `CoreFanMotionPhysicalAnnihilator322` check the actual seed and
  annihilator identities for the fixed-pair motion.
- `CoreFanOfficialSelectedRow313` factors the verified final common
  construction through the selected row, allowing unfinished exact
  leaves to be formalized separately without redoing the assembly.

The full joint chart seed and the final connection from an actual
defective family to the charged obstruction remain in progress.

## Third selector row verified

**41/76 exact local rank gates** have passed. The third selector row
((h=q=6)) is complete for the explicit shared configuration with the
actual reserved slots: all 14 local gates, four vertices and four prefixes.
See [verified source and replay instructions](./Q6-VERIFIED.md).
This is not a proof of the row's generic-defect contradiction.

The verified rational physical path now retains the original third-axis
seed, satisfies the literal Jacobian kernel equations, and can be moved
into the same Gram coordinates without changing its word. The exact
shared-cell support and the gauge-fixed low-contact domain also pass
independent verification. The full actual joint-record seed and the
final geometric contradiction remain in progress.

The intrinsic horizontal graph and vertical reserve-slot derivatives
also now give a verified full formal Jacobian rank seed for the split
literal chart, conditional on its regular common-denominator readout
(`CoreFanActualJointSeed325`).

## Literal joint-record dominance

`CoreFanAmbientRankInput327` supplies the actual common denominator at
the original seed, including the precise reassociation of the reserve
coordinates. `CoreFanJointDominance328` proves full record dominance on
any supplied nonempty open of that same chart. `CoreFanJointUnShear330`
extends the scalar unshear to arbitrary coupled graph-and-scalar guards.
`CoreFanLiteralDominance331` then realizes every such nonzero guard by
one actual configuration with its original products, quotient and
reserved slots. All four modules passed strict Lean and independent
kernel checks.

This closes the chart-level dominance step under the stated chart and
seed hypotheses, not the generic-defect transfer. The necessary contact
and flag hypotheses still have to be realized on that defective family,
and the final charged obstruction is not proved. The finite catalog
remains at 41/76 in this checkpoint.

## Literal normalized third-axis motion and the selected-row dispatcher

On one principal open of the actual maximal-defect Gram family, a fixed
third-axis complement of the original marks is invertible. The actual
normalized Gale relation annihilates the original third-axis marks; the
quotient relation and original third-factor coefficients agree on the
same data (`CoreFanMotionSeedNormalize341`, `CoreFanMotionSeedOpen342`).
The proof does not select a new unconstrained mark configuration.

The conditional assembly for the remaining selector rows is separated
from the exact finite leaves. The checked exhaustive selector
(`CoreFanOfficialDispatch346`) uses the already verified first three
rows without taking their proof packets as hypotheses. The remaining
finite inputs and the actual geometric contradiction are not discharged
by that dispatch. This is not a complete H3 proof or a submission.

The same first- and second-factor basis changes now transport the literal
normalized contacts and their projected coordinates
(`CoreFanPhysicalTransport342`). The restricted Hessian implication
puts the pair tangent in the actual bordered contact sum
(`CoreFanContactBorder340`). Restoring arbitrary private bases without
altering the scalar guard is verified at the graph-chart level
(`CoreFanPrivateBasis344`). All three results passed both checkers.
These steps do not prove the full same-record charged dimension bound.

## Exact literal chart extensions

A single open on the original labelled parameter list gives independence
of both selected ambient mark families (`CoreFanPhysicalMarkFrame343`).
The normalized Gale quotient is identified with the original third-factor
marks label by label (`CoreFanMotionSeedQuotient346`); every full-row
competitor arises from actual third marks with the same first and second
marks (`CoreFanMotionGaleMarks348`). The ambient marked products admit a
rational quotient formula with a fixed complement, recovering the
original quotient exactly at the supplied witness
(`CoreFanAmbientQuotient348`). The literal Hessian and first-order motion
checks and the support/flag consequence of contact-kernel equality are
included. These statements do not assert that equality at the general
nonfull defect or complete the charged obstruction.

## Nonfull contact and the exact low-contact scalar test

For actual maximal-rank complex marked Jacobians and maximal-slice
conormals on that stratum, nonfull third support has the same
annihilator as the full sum of the actual bordered contacts
(`CoreFanContactLegacy340`). This is proved via a genuine conormal
arc and the mixed Hessian equations, not independent replacement
planes. The verified low-contact scalar extraction
(`CoreFanExactLowFee356`) converts the exact contact-tensor rank
inequalities into the low fee condition of the charged obstruction.
The rank inequalities remain required inputs at that stage.

The restored third-axis arc and its transfer back into the original
Gram coordinates preserve the original tensor exactly
(`CoreFanMotionSeedPairs343`, `CoreFanMotionSeedRestore347`,
`CoreFanMotionRawExact354`). The (h=q+1) reserve sizes were checked
for the actual strict-domain parameters (`CoreFanHigherActualShape350`).
These are not the complete dimension comparison or the final theorem.

## Ambient guard and physical tangent dimensions

The earlier ambient quotient now transports a nonzero record guard
to a nonempty principal open of the ambient polynomial mark family
(`CoreFanAmbientGuard350`). It uses the same quotient at the witness
and a fixed complementary basis, not a separately sampled record.

The physical first/second transported readouts have been verified
(`CoreFanPhysicalActualTransport344`). The tangent modulo the true
radial intersection has dimension L, and its intersection with the
quotient contact space has dimension L−w
(`CoreFanPhysicalTangentExact347`). Neither check proves the joint
incidence dimension bound or final charged contradiction.

The actual nonfull proof is now applied on the original maximal
Gram-defect and maximal-slice chart (`CoreFanActualNonfull340`).
Its exact conclusion is P=Z for the nonfull stratum, not a
replacement contact plane or a proof of the full-support case.
It passed strict Lean and independent kernel. The full-support
stationary motion still needs integration with the literal mark
equations and the exact bounds on the common record fibre.

## Stationary literal motion and derivative of the nested flag

The stationary-at-one-mark linear solve and integration into a
literal polynomial conormal arc are verified
(`CoreFanFullStationaryLinear355`, `CoreFanFullStationaryArc356`,
`CoreFanFullStationaryLiteral357`). The fixed-mark coefficient
restriction follows from the exact rank guard
(`CoreFanFullStationaryRestriction358`). The normalized flag arc
differential derives its quotient compatibility directly from actual
pathwise containment (`CoreFanFlagArcCompat355`).
The stationary tangent still has to be supplied at the original
full-support seed with its simultaneous Gram rank guard.

Verified low-contact ingredients now separate the graded tensor
injections, the telescoping bound and the vanishing of outside
coefficients given the actual symmetry and radial tests. None of these
results closes the complete incidence bound or item 4.

## Physical cross family and incidence derivatives

The low-contact quotient dimensions are transported to one common
physical normalized cell record, and they give independent cross directions
under the stated projection hypothesis (`CoreFanPhysicalQuotient345`,
`CoreFanPhysicalLowActual346`). The exact high- and low-contact incidence
derivatives include the moving flag and, in the low case, the moving cross
(`CoreFanFoldedDerivative354`, `CoreFanNestedFlagChart358`,
`CoreFanLowArcDeriv357`). The selected-velocity injectivity and graded
projection ranks were independently checked as well.

The fixed-pair Gale kernel now has the same nullity as the literal
conormal operator by exact equality of their word images. These are
component proofs; the joint generic incidence application and the
full-support contact equality remain open.

## Full-support stationary saturation on the original seed

On the common literal Gram principal opens, assuming for each label
that the restricted third-kernel dimension is at least two, the verified
stationary-at-one-label argument equates the actual contact sum and the
actual tangency sum after adjoining the original radial span
(`CoreFanFullStationarySaturation368`). It uses the actual Hessian
conditions and the original marked Jacobian rows. This is a full local
saturation result, not the full-support contradiction.

Global literal Jacobian maximality also supplies the all-competitor
fixed-pair Gale rank comparison (`CoreFanMotionGaleMax351)).
The verified finite flag and quotient lemmas now include the exact
weighted contact sum, shortening the actual selection, the low
arithmetic cut, and preservation of the physical cross independence
under selected radial corrections. Joint incidence instantiation and
the final charged contradiction remain open.

## Unnormalized private guard on one literal record

`CoreFanPrivateChart370` identifies the normalized chart with its
restriction to the selected marks. `CoreFanPrivateReady371` lifts its
nonzero polynomial guard to the full private matrix coordinates by
invertible basis changes, while retaining the original realized scalar
and graph record. Both modules passed strict Lean and independent
kernel replay. The result is conditional on the existing
`FanReadyRecord282` and concerns polynomial guard attainment; it
does not yet supply the horizontal differential on the maximal
Gram-defect family or the charged obstruction.

## Actual full-support contact quotient and outside-label relation

`CoreFanActualContactStationary370` identifies the original bordered
contact and radial span with the stationary contact span.
`CoreFanActualContactQuotient370` passes the saturation equality to the
original radial quotient and identifies the intersection at each
tangent summand. `CoreFanMixedSameImage370` proves that the test of
each enlarged outer-flag form lies in the original conormal test image.
This supplies the image condition needed for a fixed-pair perturbation;
it does not itself show that all mixed terms vanish.

`CoreFanWeightedOutsideOpen371` proves simultaneous generic
outside-label invariance from a polynomial kernel frame and actual
relabel transport, and `CoreFanWeightedActualRelation372` specifies
the literal bordered-velocity/radial relation. The graded contact
bound still requires instantiating its entire chain on one mark family.

`CoreFanAmbientJointGuard374` retains the literal mark coordinates
together with the quotient when transferring a nonvanishing polynomial
to a principal open. Both kinds of coordinates use one denominator;
mixed monomials are not split into separate guard tests. This is
guard transfer, not full rank of the fixed-complement differential.

## Only the tested record directions are charged

`CoreFanTestedCharge376` discards all record coordinates not seen by the
literal linearized test, with no loss in the final dimension comparison.
The gauge criterion and gauge jet are verified in
`CoreFanPhysicalRecordCriterion372` and `CoreFanPhysicalGaugeJet370`.
They do not by themselves supply the frozen-gauge physical motion in
all relations among the selected quotient crosses.

`CoreFanActualContactGram370` identifies the contact quotient on the
regular original Gram chart, conditional on the individual restricted
third-kernel nullity test. `CoreFanMixedFixedPair369` constructs the
simultaneous fixed-pair rank-one inverse and preserves both the selected
slice and all pair-test images on one regular parameter guard. The
enlarged mixed Hessian identity still requires the actual common-radical
argument. `CoreFanWeightedActualOutside373` instantiates generic
outside-label invariance on the Gram relation matrix itself.

`CoreFanFoldedTested377` gives the two exact high/low fee adapters for
this projected test, and `CoreFanTestRank378` further needs only the
attained test rank to pay the specified fee and overhead. The mixed
gauge criterion is made test-specific in `CoreFanPhysicalTestKernel375`:
frozen-gauge physical derivatives must still fill the relevant projected
relations. `CoreFanActualContactSecond370` obtains the two-preimage
condition from positive quotient contact, nonzero component marks and
the long-axis inequality. Those tests and the actual-Grade selection
`CoreFanWeightedGrade375` are not a proof of the final fee on the whole
physical family.

## Literal conditions toward the mixed and low-rank comparisons

`CoreFanActualContactPositive370` supplies the two-preimage hypothesis
of full-support saturation from positive actual quotient contact on
the same regular long-axis Gram family. `CoreFanActualContactLeft370`
places every original left relation's pair velocity in the actual
bordered contact, without restricting the support to be nonfull.
`CoreFanMixedHessian374` transfers the common radical to an enlarged
Hessian once the literal original-common-radical and compatible path
inputs are supplied. `CoreFanMixedMovingGuard375` and
`CoreFanMixedPairRows376` identify and control the differentiated pair
test on the moving Gram family.

`CoreFanWeightedActualNoOutside374` supplies the exact elimination of
outside radial coefficients on the actual generic relation, conditional
on the moving-radial annihilation test. `CoreFanWeightedMovingRadial380`
computes the cancellation using only the base relation and valid moving
extensions, not an extension of the scalar relation. The simultaneous
existence of all required extensions is not asserted here.

The higher (h=q+1) path verifies the full joint candidate graph test at
the literal core (`CoreFanHigherJointCore365`) and normalization of a
direct-sum candidate in its original quotient (`CoreFanHigherCandidate366`).
The pure graph result does not include the final jointly realized reserve
scalar guard or the global defect contradiction.

`CoreFanActualContactZero370` gives the labelwise contrapositive on the
same Gram chart: restricted third nullity at most one forces the actual
quotient contact intersection at that label to vanish.

## Exact residual physical rank and left-defect comparison

`CoreFanPhysicalGaugeAddRank378` splits tested derivative rank into a
target-basis contribution from the original quotient cross image and
the physical derivative rank on its kernel of projected relations.
It does not replace those physical motions by gauge directions.
`CoreFanActualContactLeftDefect370` gives the exact same-Gram
comparison for the labelled span of every actual left relation:
equality in the support-plus-left-span dimension bound is equivalent
to equality of both corresponding subspaces. No equality of dimensions
is assumed or deduced from mere saturation.

`CoreFanLowFixedArm380` verifies the exact derivative with the selected
cross expressed as a graph in its fixed tangent arm and the outer flag
expressed as one common dual graph. In this chart the cross correction
uses only its in-arm complement, and the shared outer flag is paid once.
Existence of these normalized paths on the full actual defect family
and attainment of the needed physical test rank remain separate.

## Higher core and reserve on one original physical quotient

`CoreFanHigherJointOriginal367` transports the joint graph test to the
original physical quotient coordinates. `CoreFanHigherJointReserve369`
then attains an arbitrary coupled graph-and-scalar guard that has a
nonzero direct-sum candidate, realizing that guard on the same actual
core, marks and scalar reserve. `CoreFanHigherIntrinsicProbe376`
constructs a raw representative of any intrinsic graph point at a
normalized seed. Passing from arbitrary intrinsic guards to appropriate
direct-sum candidates for the whole branch is still separate.

`CoreFanMixedLiteralKernel371` checks the exact original Jacobian
kernel equivalence, including the radial equations.

`CoreFanPhysicalChartCells376` identifies the literal record coordinates
with the scalar and private graph slots. A single rowwise source
automorphism preserves the individual pair domains and transports cross
columns without changing the target flag (`CoreFanPhysicalRowGauge380`);
its readout fixes the selected scalar columns
(`CoreFanPhysicalRowReadout382)). The cross-coordinate derivative
depends only on the in-arm quotient
(`CoreFanPhysicalCrossOverhead381`), with no additional dimensions
charged to that reparametrization.

## Original common radical and exact literal perturbations

`CoreFanMixedCommonGeneric378` proves the common radical of the
original support on the actual Gram chart, deriving it from one
stationary-conormal tangent and the moving pair-test ranks.
`CoreFanMixedLiteral371` and `CoreFanMixedActualArc372` give the
actual rank-one perturbation on the original marks with each required
pair-test image preserved. `CoreFanLowArmRank381` gives the verified
finite-dimensional bound for the low fixed-arm chart, conditional on
its differentiated incidence.

`CoreFanMixedFullRadical379` combines all of these with saturation on
one principal Gram open. For full support and the stated at-least-two
restricted third-kernel condition at each label, every enlarged
outer-flag form in the fixed-pair kernel has zero mixed Hessian against
the actual radical and contact kernel. The original common radical is
not a premise of this endpoint. This proves the mixed vanishing, not
the final upper/lower tensor comparison or defect exclusion.

## Tested derivative from the mixed chart

`CoreFanPhysicalRestoredTest388` constructs surjectivity on the low
selected contact tests from the intrinsic scalar-plus-graph derivative
in its literal cell codec and independent prequotient cross columns.
It does not require an outside-elimination hypothesis or assume
surjectivity of the whole contact-test derivative. The private row
variables preserve each actual pair domain and target flag, and the
inverse-transported cross variation incurs only the original in-arm
overhead, as checked by the accompanying private gauge arcs.
The intrinsic derivative must still be aligned with the actual defect
chart, selected contact frame and vertical Gale/flag derivative.

`CoreFanPhysicalTestRank389` computes the exact low selected-test rank
from this derivative, while `CoreFanPhysicalHighTest390` obtains the
exact high rank for an embedding of retained literal cells, avoiding
double charges for shared cells. Both are conditional on the intrinsic
scalar-plus-graph derivative at the underlying allowed chart.

## Prescribed actual conormal arcs and the original vertical charge

`CoreFanPrescribedTangent400` constructs an original literal
Jacobian tangent from any prescribed conormal derivative satisfying each
bordered contact compatibility and killing all original radial columns;
it is not confined to a stationary rank-one derivative.
`CoreFanPrescribedArc401` integrates this tangent with the exact
prescribed physical first coefficient on the maximal-rank mark locus.

`CoreFanPhysicalCharged399` uses the same actual tested record in the
rank comparison and proves vertical zero upon freezing all private row
variables on the original Gale directions. `CoreFanPhysicalChargedSeed391`
applies the low tested rank to the exact fee without assuming a separate
test-surjectivity or rank bound. The actual common-chart incidence, Gale
flag compatibility, and geometric charge still have to be supplied.

`CoreFanWeightedKernelArc381` gives actual kernel sections from one
polynomial frame on the common principal open. The exact Gram matrices
for the outer flag and its fixed-label intersections, principal-open
continuation, and actual outside-label radial jet are checked in
`CoreFanWeightedFlagMatrix382`, `CoreFanWeightedRegularArc383` and
`CoreFanWeightedOutsideArc384`. These provide the section inputs, not
yet the final geometric upper/lower comparison.

In the higher branch the canonical rank seed
(`CoreFanHigherCandidateSeed374`) and its exact original-quotient
readback (`CoreFanHigherCandidateRead373`) support the separate rank tests;
`CoreFanHigherKeepChart372` combines a rank seed with a graph probe
without replacing the latter's chart. The generic joint endpoint is
still separate.
`CoreFanActualContactFullWidth392` identifies the fixed-pair kernel
nullity with the full-support outer intersection when the actual left
defect is zero, and adds the quotient contact width to recover the
original conormal support dimension.

`CoreFanPhysicalHighChargedSeed393` supplies the analogous high charged
endpoint with no independent test-rank premise.
`CoreFanPhysicalIntrinsicSeed392` proves exact reindexing and preserves
the vertical kernel of the rational seed Jacobian;
`CoreFanPhysicalSelectedFrame394` gives the pointwise selected-frame
relabeling. The same-chart geometric incidence is still a premise.

## Higher actual record from an arbitrary intrinsic probe

`CoreFanHigherActualJoint377` gives the actual (h=q+1) mixed record
from an arbitrary intrinsic chart shift and a coupled guard at the exact
critical dimensions. The proof forms the rank seed on the same chart,
retains the original graph guard, and realizes all marked graphs with
literal scalar reserve and kernel products on the same configuration.
This closes the higher actual record construction, not the higher
generic-defect exclusion or the whole of item 4.

`CoreFanContactKernelJet404` proves that any exact kernel section with
the same initial vector gives the same normal first jet. This permits a
section preserving a single labelled intersection to test the same
normal derivative as an extension in the full outer flag.
`CoreFanWeightedEliminateJet390` gives the moving-radial first-order
elimination on the literal outside-label arc when supplied the
selected/common polynomial annihilations and the actual base relation.

The common radial and selected tangent polynomial annihilations are
independently verified on the literal outside arc
(`CoreFanWeightedSelectedFreeze385`, `CoreFanWeightedRadialAnnihilation386`);
common and selected kernel sections can be chosen simultaneously on
that same arc. The remaining step is to instantiate these clauses for
every actual relation and traverse the zero-loss graded lower bound.

## Upper comparison from one prescribed incidence curve

`CoreFanTensorUpper403` proves the sharp dimension comparison for the
actual labelled tensor spans once annihilating bilinear forms extend.
`CoreFanContactLinearJet405` gives one linear normal derivative of the
outer kernel and identifies it with the derivative of every exact
section through the same point. `CoreFanContactArcUpper407` uses this
to extract the upper bound from a single common kernel curve: old
support sections recover the prescribed bilinear form; sections of the
enlarged labelled intersections test its extension.
`CoreFanContactPairJet408` proves the latter zero test by differentiating
the literal moving pair equation and using the verified mixed Hessian
vanishing. Applying this on all prescribed actual Gram arcs still
requires simultaneous normalization and the original support readout.

`CoreFanRationalMatrix410` produces one common matrix denominator along
the actual rational Gram arc. `CoreFanRationalKernel411` transports its
kernel sections and the common normal derivative to these exact Gram
coordinates, retaining the original marked readout on the guarded locus.

## Receipt 39 preparation replay

The two packed preparation identities for receipt 39 now replay in
small exact blocks. The preparation and the gate implication itself
passed strict Lean and independent kernel checks under the same memory
cap. The theorem that the actual reduced physical matrix has full rank
and the final receipt join are still separate; this does not increase
the number of fully verified local gates.

## Actual outside correction, vertical quotient and mixed germ

`CoreFanWeightedOutsideVanish394` proves the outside coefficients
vanish for every literal scalar relation on one generic Gram open
when the actual selected intersection contains a nonzero form.
It uses the proved outside-mark movement and symmetry rather than
assuming the moving-radial acceptance. To finish the graded lower
bound, the remaining projection estimates must be instantiated on
those same relations.

`CoreFanActualVerticalJet412` and `CoreFanActualVerticalColumns413`
deduce the coincident normal vertical jets from actual sections of
one moving kernel and read them on the original support columns.
The charge also uses the existing exact original vertical rank
identity. `CoreFanPhysicalActualSeed412` aligns a full-rank
Jacobian witness of one fixed rational chart with the actual generic
open and literal germ, including the equality of vertical kernels.
The existence of that full-rank witness on the fixed chart remains
an independent geometric step.

`CoreFanHigherDispatch410` derives the h=q or h=q+1 numerical split
at the exact critical widths. `CoreFanActualTensorUpper417` obtains
the enlarged labelled zero test from the true pair equation and
mixed Hessian vanishing, and then the sharp labelled tensor upper
bound given the common actual arc sections.

`CoreFanOldSupportRead418` identifies the old-support normal
derivative directly from the prescribed physical conormal first jet,
once the numerator solves that same outer kernel. The original support
coefficients are reused unchanged. `CoreFanHigherAmbientAdapter412`
identifies the quotient from any physical witness with the inverse-tail
of one fixed universal original mark/complement chart.

## Simultaneous true outer and labelled sections on the physical arc

`CoreFanActualStack416` obtains the common outer matrix and all
label-specific pair sections on the same actual generic Gram chart.
Regular rational parameters use the original literal pair equation;
the exact common-kernel and pair equations hold as polynomial
identities. `CoreFanWordOuter419` shows that all numerator columns of
the old support solve the very same polynomial outer kernel, using
literal support containment under the original Jacobian.

`CoreFanPhysicalFracIndependent415` derives fraction-field algebraic
independence from guard attainment on a fixed rational chart;
`CoreFanHigherLiteralAmbient416` and `CoreFanHigherAmbientOpen414`
realize the physical marks and quotient via this fixed formula and its
common denominator. The characteristic-zero full-Jacobian converse
remains separate and is not inferred from a conditional seed theorem.
`CoreFanHigherOfficialCases415` picks the actual critical integer
ceiling and exhausts the h=q and h=q+1 alternatives.

`CoreFanWeightedShortLift395` lifts an actual projected relation
of the selected contact velocities to selected radials only, using
the proved actual elimination of outside coefficients. This is not
yet the total graded lower bound. `CoreFanRadialPlaneJet421`
derives the vanishing of the first outer-flag jet on every old radial
from exact moving-radial equations and the base annihilation of the
actual pair velocities.

`CoreFanActualRadialJet422` derives the moving-radial polynomial identity
from the same evaluated outer kernel on the actual rational chart.
`CoreFanFullUpperTangent431` puts the prescribed pair velocities in
the original contact span using full-support saturation.
`CoreFanRadialQuotLift424` lifts a bilinear test on the original
marked radial quotient without changing the prescribed evaluations
and keeps the ambient lift zero on the original radials.

`CoreFanQuotientContactRead428` constructs one contact-quotient
readout and proves that its value on each radial-annihilating first
jet is independent of the chosen contact lift.

`CoreFanQuotientUpper430` proves the sharp upper comparator directly
in the marked radial quotient. The old support readout and the enlarged
labelled sections share one outer kernel. The latter supply their
normal vanishing by differentiating the genuine moving radial and pair
equations and using the mixed Hessian conclusion. What remains is the
assembly of all these curve inputs for the full actual defect family
and comparison with its graded lower bound.

## Receipt 39 complete

`CoreFanCert39W200Join251` establishes the exact local rank gate for
receipt 39 at its pinned physical configuration. The packed evaluator,
all 38 physical readback strips, all 19 inverse strips, their aggregates,
and the final joined theorem pass strict Lean and independent kernel
replay with unchanged resource caps. No new numerical assumption is
used. This is one additional local gate (42/76 including the two pilots),
not closure of the q=7 row, item 4, or rectangular H3.

## Short actual contact rank and prescribed upper motion

`CoreFanWeightedActualProjection428` gives the selected short contact
rank lower bound on the actual Gram configuration with actual bordered
lifts and the checked second-factor projection. It uses the proper
prequotient pair tensor coordinates and the checked outside elimination,
not an independently sampled contact family. `CoreFanWeightedGaugeLift427`
supplies a gauge-fixed lift of an entire actual projected plane when the
two true radial directions are in the local kernel. The full graded
lower bound still needs the actual full-plane choices and filtration.

`CoreFanActualUpperVelocity425` lifts old-support bilinear tests to
actual admissible conormal velocities in the marked radial quotient.
`CoreFanPrescribedTangencyArc427` keeps every pair velocity in its
literal first-test kernel while realizing the prescribed conormal jet.
`CoreFanUpperGuardedArc437` recovers exactly the original raw
Gram point and keeps every given nonzero principal guard along the
same rational curve. `CoreFanSimultaneousOuter442` then puts old
numerator columns and all labelled outer sections into one polynomial
outer kernel, including the exact pair and radial equations.

`CoreFanHigherActualRational439` supplies one fixed denominator and
numerator family for the exact critical higher joint readout, with
literal domain equivalence and direct guard attainment. The final
characteristic-zero existence of dual derivations is still needed
for the Jacobian rank argument. The specializations from such
derivations in `CoreFanPhysicalDualSeed424` are verified.

## Full-support contact-tensor upper comparison on canonical physical spaces

`CoreFanFullActualUpper448` constructs the prescribed conormal motion,
transports its original Gram guard, and supplies the common outer,
labelled pair, and radial equations needed for the upper comparison.
`CoreFanFullCanonicalUpper449` specializes it to the actual original
support-pair kernels, enlarged outer-pair kernels, and true labelled
contact images in the marked radial quotient. Under full support and
at least two restricted third-kernel dimensions at every original
label, on the common regular maximal-rank Gram open it proves
`dim M_Z + dim P · H ≤ dim M_P + dim Z · H`.
The old/enlarged spaces and their lifts are not extra hypotheses
in the canonical statement. No moving upper-curve input is assumed.
The exact old tensor rank, graded lower bound on the same flag, and
final charge/defect exclusion remain separate.

`CoreFanCoefficientWidths452` verifies the monotonicity of adjacent
coefficient losses and the exact quotient rank of an outside coefficient
space, when the one-step dimensions are exchanged symmetrically.
`CoreFanContactOmission453` shows that equal omission ranks and
contact span dimension less than the number of labels force omission
to preserve the span. These rank hypotheses still need to be established
on the literal common Gram flag.

`CoreFanContactGradePartition454` and
`CoreFanActualGradePartition455` use the exact splitting of the
surviving labels into a selected prefix and all remaining outside labels
to feed the tensor filtration. They verify the local grade inequality
once the actual surviving span and outside coefficient projection ranks
are supplied.

## Marked tensor identity interfaces and exact contact relabeling

`CoreFanFullMarkedUpper458` strengthens the actual full-support
comparison: the old tensor need retain only the line spanned by
the original marked conormal slice at each label, not the full
old pair-kernel intersection. `CoreFanMarkedContactRank456` identifies
its dimension with the rank of the actual sum of labelled marked
simple tensors and computes that rank by rank-nullity.

`CoreFanActualLeftLocal458` places each original left-relation
velocity in its own labelled bordered contact image, not only in the
total contact sum. `CoreFanOldRadialKernel457` proves the corresponding
kernel comparison with exact restoration of the old radial
coefficients. `CoreFanWeightedBorderRadial429` verifies that both
original pure radial arm vectors lie in the literal bordered kernel
from the actual original conormal equations.

`CoreFanContactRelabel457` proves that permuting the literal marks
preserves the same actual Gram conormal and whole contact sum,
by transporting each bordered pair/Hessian separately. No iid
contact-plane or unstated symmetry assumption is used here.

## Actual short-contact rank for the complete local quotient images

`CoreFanWeightedCanonicalShort433` chooses gauge-fixed linear lifts
of each entire old bordered contact quotient image. With a nonzero
form in the actual selected common intersection and the stated
short projection guard, the sum of their dimensions is bounded by
the dimension of their sum on that same physical Gram configuration.
`CoreFanWeightedPrefixMatch434` identifies this sum with the actual
filtered prefix contact subspace in the original radial quotient.
This is the canonical short-family lower bound, not the full
weighted lower estimate on the whole coefficient flag.

`CoreFanFlagSymmetry460` proves equal coefficient intersection ranks
at equal cardinality on a single generic Gram open, from the actual
outer-kernel and pair-test relabeling. `CoreFanTerminalFirstSlices466`
verifies terminal first-slice spanning from a literal coordinate
configuration with distinct outside product slots.

`CoreFanOldLiftRank456` proves the exact old tensor projection-loss
rank formula under the literal containment, and
`CoreFanOldDecomposableSlice464` recovers the actual per-third-coordinate
quotient equality from the true lifted left equations.
`CoreFanPhysicalDerivSimpleLift461` verifies the elementary separable
simple-extension derivation construction;
`CoreFanPhysicalFracLift463` verifies fraction field localization.
The general transcendence-field presentation is still separate.

## Exact literal Jacobian gauge and radial restoration

`CoreFanLiteralGaugeExcess470` accounts for exactly two pair-velocity
scaling directions per original mark and relates the dimension of the
projected left kernel to the actual Jacobian rank. Nonzero original
coordinates follow from radial independence and the stated local
radial-intersection hypothesis.
`CoreFanLiteralRadialRestore471` extends pair velocities to a genuine
left-kernel element whenever their third-coordinate sums lie in the
original radial span, by choosing the compensations independently on
each coordinate. Identification of the full projected kernel with the
marked contact relation space is not claimed here.
`CoreFanMarkedContactSlices472` identifies that marked contact
relation with one explicit vanishing sum for each third coordinate.

`CoreFanContactSubsetSymmetry465` proves equal-cardinality symmetry
for the actual selected contact sums modulo the original radial span.
`CoreFanTerminalFlag468` proves the selected terminal coefficient
intersection zero on a generic open, under the exact slot budget
`a*b ≤ r + k*(b−1)` and `k ≤ a`. These statements do not yet combine
the whole weighted flag or close the item-4 range.

## From actual Jacobian relations to the exact marked tensor count

`CoreFanLiteralContactRange474` identifies the projected literal
left kernel with the marked contact relation space under two explicit
local hypotheses: each marked contact vector admits an original pair
lift, and projected literal left relations belong to the labelled
contact space. It gives an exact rank formula, with the two scaling
directions per mark retained in the count. The remaining interface
checks these hypotheses for the canonical old contacts on one Gram
open rather than merely an arbitrary given family.

`CoreFanActualContactOmission473` uses actual quotient span symmetry:
if the full quotient contact span has dimension below the number of
marks, removing any single label does not change the span.
`CoreFanWeightedPrefixRank435` makes the short-family rank estimate
directly in the actual filtered quotient, under its stated common
nonzero form and projected-independence hypotheses. A proof of the
full weighted lower bound is still separate.

`CoreFanLiteralContactEmbedded476` verifies the same exact rank
identity in a native support and an injectively embedded native
coefficient space. The stated local conditions apply to actual lifts.
`CoreFanTerminalAutomatic477` proves the zero terminal intersection
simultaneously for every label subset of size
`ceil((a*b-r)/(b-1))`, under `b≥2` and `r≥a`.
`CoreFanActualFullMarkedRank479` specializes the rank identity to
the original marked contact planes at a full-column-rank conormal
and a maximal-rank literal Jacobian. The input that each projected
left relation is tangent to its own marked contact is now proved,
not assumed. Stationary contact containment in the chosen coefficient
space, radial independence and exact radial intersections remain
explicit hypotheses. This is not an official GridSpan proof.
At the literal expected critical rank in the strict domain, the same automatic terminal conclusion follows: CoreFanTerminalExpected479.

`CoreFanActualOldRankOnUpperSeed480` now evaluates this exact old
marked tensor rank on the very same original Gram seed as the upper
bound, with the stationary support property verified rather than
taken as an extra hypothesis. The remaining chart, full-column rank
and radial hypotheses are explicit, and the weighted all-grade
lower bound and terminal GridSpan implication are still separate.

## Two more checked local gates and exact upper rank charge

`CoreFanCert36W200Join251` and `CoreFanCert42W200Join251` prove
two further literal rank gates with strict Lean and independent
kernel replay. These make 44 of the 76 local gates with the two
pilots included; this is not all formats or a proof of Item 4.

`CoreFanFullMarkedRankCharge481` combines the exact old marked rank
and the full-support upper estimate on a single original Gram
configuration, with the existing chart and radial guards.

`CoreFanCert34W200Join251` closes another original rank gate, bringing
the count to 45/76 with two pilots. The whole row is not closed.
`CoreFanWeightedActualPrefixes439` puts the short-prefix coordinate
and quotient-independence constructions on one shared chart for a
fixed finite collection of actual prefixes. Its width and nonzero
common-flag hypotheses are still exactly the stated hypotheses.
`CoreFanActualLocalGrade488` verifies a single relative grade bound
from the actual coefficient flag exchange and original tensor
generators, with label omission as an explicit premise.
`CoreFanActualLabelContact490` identifies the true local image with
the native marked contact image before the radial quotient.
`CoreFanFlagRestriction485` identifies the rank of the next nested
tensor restriction inside the preceding actual coefficient space.
`CoreFanPhysicalPrimitiveAdapter487` links a primitive generator
and the finite-coordinate rational-field construction to the
elementary derivation tower; the existence of the generator and
of the enlarged independent family is not proved by this interface.

`CoreFanActualNativeOmission491` proves the native contact planes
span the native quotient and that omitting any one label preserves
the span whenever its dimension is below the number of marks.
`CoreFanCriticalContactBudget489` proves that both the actual
deficit and the terminal prefix size are below the number of
original marks strictly above the middle axis sum.
`CoreFanActualOuterAxis492` and `CoreFanContactTensorAmbient496`
identify the labelled native tangent coefficient axes and their
ambient tensor rank, without replacing the original contacts.
`CoreFanFullMarkedRankChargeAligned495` exposes equality of
the original upper-bound Gram kernel and the empty prefix.
`CoreFanUpperRawReplay499` proves that the upper bound's seed
reproduces the same good literal Gram point from its marks and
evaluated conormal.
`CoreFanFullContactChargeCancellation490` verifies the final
arithmetic cancellation assuming simultaneous upper and lower
ranks. The unrestricted H3 statement is not claimed.
`CoreFanFullMarkedRankChargeAmbient497` states the actual upper
charge directly in the ambient tensor generated by the singleton
coefficient flag with the same native labelled contact planes.

`CoreFanNativeMarkedShort501` reaches the actual native contact
space for the consecutive prefixes of the terminal flag, with the
stated low-width guard and a common coefficient form supplied by
nonzero actual prefix space. `CoreFanExpectedCharge502` verifies
deficit and rounding charge arithmetic at the literal expected rank.

`CoreFanActualMarkedFiltration491` telescopes all the actual
coefficient/tensor grades on the same Gram point, starting from
the original labelled tensor and restricting it rather than
resampling it. The short-prefix and native omission inputs are
explicit at this interface. The proof works with the sequence of
ranks of dependent tensor carriers, not a fictitious fixed type.
`CoreFanNativeWeightedLower498` establishes the total lower bound
in the true quotient contact space using the verified terminal
prefix, native omission and the strict-domain contact budget.
The initial widths and genuine short-prefix rank estimates are
open inputs of this entrypoint.

`CoreFanNativeWeightedLowerAssembled503` derives the complete
native contact lower bound from the checked short-prefix family on
the same Gram chart, under its explicit low-width, terminal-prefix
and local plane-size inputs.
`CoreFanFullActualContactCharge500` matches the ambient upper and
native lower estimates on a single good original Gram point and
cancels to the stated full-support contact obstruction. The initial
widths, short-prefix requirements and local ranks remain explicit
in this entrypoint. It is not the unconditional Item 4 or H3 proof.
`CoreFanFullActualContactChargeLow507` verifies the low-width
full-support charge with the actual short-prefix rank and uniform
native plane rank, and instantiates the exact literal critical
rounding and corank counts. The stated chart, low-width and
full-support conditions are not claimed on all inputs.

`CoreFanCert43W200Join251` now also passes the canonical strict
Lean path and independent kernel replay, using the original source,
target and physical rank certificate. This makes 46/76 local gates
including the two pilots. The official aggregated row and Item 4
are not closed.

## Fixed-chart rational Jacobian bridge and further literal checks

`CoreFanPhysicalFinitePresentation490` constructs the characteristic
zero derivations from algebraic independence in the genuine rational
field of the original finite coordinates. `CoreFanPhysicalDominantSeed491`
and `CoreFanPhysicalActualDominance492` use that to obtain a full-rank
original Jacobian and then the strict intrinsic differential.
The actual higher record's fixed-chart guard hitting and its
pointwise germ alignment are still explicit inputs; this is not
a proof of dominance for that whole record family.

`CoreFanCert35W200Join251` adds one verified literal rank gate,
bringing the count to 47/76 including pilots.
For the already counted #47, `CoreFanCert47W200Vertex250` and
`CoreFanCert47W200Prefix257` now verify the actual vertex and
prefix interfaces. This does not increment the gate count or
close an official row by itself.

## Native contact span after multiple omitted labels

`CoreFanNativeCover515` verifies that any original label subset
whose cardinality is at least the full native contact rank spans the
whole native quotient on a common good Gram open. This generalizes
one-label omission without replacing the actual contact planes.
`CoreFanBasicContactSelected516` combines independently selected
kernel directions and the projected outside planes into the basic
rank lower bound, assuming the complement conditions explicitly.
`CoreFanCriticalComplementRoom520` proves the required strict count
of marks, including room above the third-axis dimension after a
single deletion and enough labels after extracting the complement.

`CoreFanFullActualContactChargeLowGood512` proves the maximal
Jacobian, literal conormal kernel, and radial independence and
intersections on the same generic Gram open; full support and the
remaining local nullity and width hypotheses are not inferred from
this theorem.

`CoreFanNativeNonfullRankGram513` proves the old marked-tensor rank on
the original nonfull-support Gram chart, with exact loss
`(c-p)*(E-p)` in passing to the true support. Containment and lifts
are proved using native local contacts. The separate contact cuts
are verified in `CoreFanNonfullContactCut515`.
`CoreFanFullActualContactChargeSelectedLowGood516` reads the low-width
hypothesis from the actual common coefficient width and the chosen
critical integer. `CoreFanOldRankPhysicalBound517` proves the old
restriction nullity bound for the longer axis given nonzero local
mark coordinates; full support itself is not asserted.
`CoreFanActualScalarDimensions513` verifies the exact flag dimension
plus native contact rank equals the deficit of the original radial
space. `CoreFanFullActualBasicCharge518` reduces any proven concrete
basic rank contribution on the original chart to the exact scalar
inequality, without replacing its tensor span.

## Actual selection transport and scalar bridge

`CoreFanFoldedGenericWitness528` produces an actual selected polynomial
rank from the fixed original chart given its generic width and local
nullity. `CoreFanFoldedMarkedRankTransport524` then transports such
a rank to every eligible selected set and outside test on a single
generic open, using the actual relabel of the conormal and marks.
`CoreFanFoldedActualBasicLower526` uses the projected rank conditions
to get the basic lower estimate for the same native tensor, using
the verified native outside span, not independent resampling.
`CoreFanFullActualContactChargeSelectedLowComplete520` specializes
the exact low-width full-support charge with the actual numerical
selection and automatically supplies the common Jacobi, radial and
local nullity guards in its stated range; full support and the low
width branch itself are not assumed to cover all instances.
`CoreFanScalarFeeFromCharges517` connects the two contact
inequalities to the exact scalar fee. The separate movement budget
and official integer-grid implication are not inferred from this
interface.

## Direct connections in the existing paper route

`CoreFanFullActualLowScalarFee531` verifies the scalar fee for the
low-width full-support branch. It joins the existing actual upper
and both lower comparisons on one shared Gram point, uses the
critical rounding exactly, and counts the genuine contact width.
The branch and the positive-corank/width inputs remain explicit.
In particular this is the fee input of
`CoreFanPhysicalLowTerminal402`, not the complete movement budget.

`CoreFanNonfullAmbientBound537` establishes the true nonfull upper
comparison in the native contact tensor, using the actual exact
identity between the support and outer coefficient space in that
branch. Together with the already verified exact old-rank loss,
this is the upper half of the original nonfull contact comparison.

`CoreFanMotionActualSeedWord532` and `CoreFanMotionWordScale536`
verify that the moving support word reads back from the actual
conormal and original marked third vectors, and can share the
cleared border's first scalar factor without changing its derivative
modulo the starting support. The linear variation of the actual
annihilator and the equality of the two physical readouts required
for the separate movement budget are not claimed here.

`CoreFanHigherActualDerivative534` reuses the original h=q+1 literal
fixed-chart dominance `higher_actual_rational439` and the verified
Jacobian converse: it obtains an actual full-rank derivative of the
literal stored scalar and projected graph record on any supplied
generic open of that original chart. It reads the pivot conditions
back at the selected point and preserves the exact vertical kernel
when splitting the record outputs. No new rank witness is assumed
and no h=q roster substitution is made.

`CoreFanNonfullActualLowScalarFee539` sends the actual nonfull rank
comparison to the same scalar endpoint as the full-support proof.
Its conditional input is the weighted bound in the identical native
tensor (besides the stated width/corank conditions).
`CoreFanMotionPivotDerivative541` identifies the normalized first
conormal coefficient on each original fixed-pair arc as a fixed
linear readout of the admissible word velocity, using the exact
selected pivot recovery. No new curve or unrelated tangent is chosen.

`CoreFanNonfullSelectedLowFee546` supplies the weighted lower bound
from the same generic selected low-width configuration, so it is
no longer an external hypothesis of the nonfull scalar-fee branch.
This and the full-support fee still do not prove a physical movement
budget.

`CoreFanFrozenBorderWord542`, `CoreFanFrozenBorderRead543` and
`CoreFanFrozenBorderFirst545` read the true fixed-pair border as
a linear function of the conormal and its already-read marked word.
Their verified coefficient formula uses the same cleared support
word and the same scalar in its first coefficient. The Hessian
therefore does not require a separate derivative of the third
marks. Contact-flag motion rank and the physical incidence readout
still have to be identified for the grid obstruction.
CoreFanFrozenActualArc548 identifies the cleared polynomial border with the evaluated original border along the entire guarded arc, when fed the exact marked-word readback and fixed pairs.

## Actual full-support moving annihilator on the original Gram seed

`CoreFanSameGramWordArc549` realizes the cleared border and marked
support word simultaneously on the same original Gram arc. Its
constant pair readout, original ordering, common first scalar,
derivative, and pointwise support word are explicit. 
`CoreFanSameGramFullMotionCharge552` uses the exact word-support
derivative `CoreFanMotionSupportCovectorRank550` and genuine
annihilator membership `CoreFanFrozenContactWord549` to prove the
HIGHER vertical lower charge on the full-support branch:
`1+r*w ≤ rank(dZ)+c*dim Z`. It retains the whole-border derivative
readout with a linear dual section, not just the numerical lower
bound or the restriction to the old support. The uniform literal
fibres and maximality of the original chart's border are stated
inputs of this entrypoint. The separate comparison with the
fixed-record incidence and the official GridSpan proof remain open.

## Generic full support and the common original-motion comparison

Strict Lean and independent kernel accepted `CoreFanGenericFullMotionCharge556`,
`CoreFanMaximalLiteralWordSupport559`, and `CoreFanSameGramMotionCharge558`
with standard axioms only. 556 instantiates the full-support movement charge
on the common generic raw Gram chart, retaining the explicit rank and
positive-defect premises. 559 transfers maximal support to the original
literal word family at constant Gale rank. 558 supplies the same original
movement lower bound and whole-border readout in either allowed support
branch, conditional on maximal support, width, and uniform actual fibres.

This is not the fixed-record incidence comparison. The nonfull uniform-fibre
premises and the identification with the derivative and cancellation of
physical fixed-record incidence still have to be discharged before this
closes the CORE_FANS branch; no new finite example is counted.

## Both supports on one generic chart; original radial quotient

The common generic raw Gram chart now supplies the entire lower-bound
comparison for both support strata under the proposed span defect. In the
nonfull stratum the actual coefficient space equals the conormal column
space, so the common width immediately gives the fixed fibre dimensions.
The positive corank is a consequence of the assumed defect, not an additional
premise. No finite cases or alternate configuration are used.

The actual whole-contact derivative has representatives along the same
fixed-pair arcs on the maximal border-and-projected-rank open. Its values
lie in the radial-annihilator quotient because the original radial columns
have simultaneous zero border value and zero border derivative. The
quotient inclusion preserves the motion rank. The fixed-record incidence
upper comparison on physical tangent directions has not been proved by this
checkpoint. Item 4 remains open.

## Physical chart: shared raw Gram marks and pinned record derivative

Strict Lean plus an independent kernel replay checked the common
physical/raw Gram pair variables (565, 568) and proved that the literal
physical quotient is exactly the quotient by the original radial span
(567). The free complement is independent of the raw Gram variables.

For the existing h=q+1 physical construction, guard hitting can be
witnessed with the prescribed labelled marked pairs pinned to their
coordinate vectors (569–570). Substituting these fixed values preserves
density of the scalar/private graph record (571–572); its derivative
on that pinned chart is still surjective (573). The pointwise upper
comparison (566) needs only one auxiliary flag jet per direction rather
than a globally linear choice of all such jets.

The fixed-record upper rank comparison is not yet established. The
arbitrary-open alignment (568) is for the unpinned chart; the raw Gram
flag on the pinned chart must still be shown compatible with the
normalized coordinates in the differentiated incidence. Item 4 and
the official H3 theorem remain open.

Each retained pinned cell is an actual pair tangent direction at its
designated original label (574). If the pullback of a quotient covector
annihilates that tangent, the covector evaluates to zero on the exact
physical quotient column (575). This is the pointwise vanishing
identity to differentiate. It is not yet the derivative cancellation
for every augmented physical direction on one normalized Gram chart.

## Differentiated pinned incidence and one translated raw Gram chart

The owned-cell identity survives an arbitrary private basis change within
one owner (577). On an actual pinned curve with a covector in the genuine
owner annihilator, the derivative of the quotient record cell cancels the
derivative of that covector (583). The two terms use the same physical
cell and curve, and the pointwise zero is proved, not assumed in
addition. The fixed normalized private frame can be rebased without
changing the projected graph range (579), and restoration of a private
row along that physical curve gives the exact derivative used by the
rank test (582).

The completed quotient reads each radial-annihilating covector using
its actual complement (576); both the covectors and their flag quotients
transport by the fixed vertical equivalence without changing evaluation
(581). A nonempty ambient Gram open restricts to a pinned open after
one fixed invertible pair-basis transformation (584). This is not a
claim that the unchanged Gram open is generic on the pinned slice.

Still needed for the final upper rank comparison: construct and count
the auxiliary flag jets in one normalized chart for every augmented
physical direction, and identify the resulting vertical motion with the
previous lower-rank differential. Item 4 is not closed.

In addition, the exact quotient-cell readback equals the actual restored
private curve (587), and differentiating gives the cancellation written
with the physical rank-test record derivative itself (588), conditional
on the genuinely moving owner covectors along the same curve. The fixed
basis transform preserves the ordinary labelled pair tangent by exact
pullback (585); the raw Gram open can therefore be carried on a concrete
translated pinned chart (586). No numerical cases were added.

On any affine direction of the actual raw Gram chart, prescribed outer and owned-intersection covectors extend to regular polynomial sections on that same line (580).

## Common outer/inner derivatives and rank-preserving coordinate chart

Nested flag jets in arbitrary differentiable outer and inner bases are
read in one common frame: the projection of an inner first derivative
is the outer first derivative applied to that inner basis (590). The
remaining in-flag coefficient splits into the inner quotient motion
and the inner basis motion. The latter vanishes in the actual retained
tests (589/591). Complementary columns exist for the specified
injective frames (594), and the outer quotient derivative is carried
to its matrix coordinates by an exact rank-preserving linear
equivalence (595). With the real and vertical jets as inputs, the
high-contact upper comparison now closes in these coordinates (596).

The canonical lower-bound residual is also read by a true polynomial
outer section in the physical quotient, with no independent choice of
a flag differential (592–593/597). At the higher-record end, the
normalized readback and rational dominance carry the actual canonical
mark embedding explicitly (377/570/572 Canonical).

Not yet closed: instantiate the common chart and both jet families on
a single actual physical/vertical base with the needed simultaneous
inner sections and tests. The charged comparison theorem still takes
those actual jets as hypotheses. Item 4 remains open.

The genuine vertical outer section now comes from the very same original fixed-pair Gram word and reads in the constant physical quotient with the exact canonical residual (598).

A physical affine direction through the translated pinned chart is exactly an affine direction in the same raw Gram variables (599).

## Same original word: labelled contact sections and high test data

The original fixed-pair Gram word now exports its actual rational
coordinates and denominators (605). One regular guard on that same
arc supplies both the whole annihilator and the prescribed inner
sections for all original labels (606–607, 613). Independently,
a generically valid raw Gram configuration and the surjective
derivative of the canonically indexed pinned physical record occur
at the same source point after one fixed invertible change of the
pair bases (610, 612, 614). No finite cases are used.

The normalized and transformed physical quotients have the exact
transported radial kernels and the same quotient values (608).
Reading a transported true covector on the actual complementary
columns gives precisely the physical covector and preserves its
owner's zero pairing (602–603, 611). The completed outer frame gives
one common local frame for every inner derivative when the true
ranks are fixed (604). Both base frames come from the exact original
coefficient subspaces (609). The canonical high branch takes all
owned cells with no double count, and the high-width scalar fee is
now certified at the stated higher format (601).

The conditional rank comparison still needs the completed
assembly of all physical and vertical first-jet witnesses in one
base chart. In particular the low-width branch and the other
record height have not been closed here. Item 4 remains open.

At that physical base all selected inner frames and the one outer frame can be chosen together, with the exact transported singleton ranges and zero evaluation on every owned cell (615).

## Actual direction jets on the physical and vertical charts

Along an actual affine direction the original word gives polynomial
sections for the chosen whole and labelled coefficient subspaces (619).
Reading their transported covectors in the moving physical quotient
keeps the prescribed initial values and entire labelled membership
predicate, with actual coordinate derivatives (617, 622). The same
generic dimension guard keeps the quotient flag dimensions fixed
(618), and the simultaneous section columns assemble to outer/inner
matrix jets with the exact nested relative derivative (620).

The canonical physical record derivative can be read on the fixed-pair
affine line and rebased to the actual normalized private frame at the
seed (621). The real-direction cancellation is verified using the
transported owner conditions with the genuine physical cell derivative
(623–624). For the fixed-record directions, frozen raw pair coordinates
read as the same physical first/second marks, and genuine singleton
membership gives zero against the fixed cell derivative tests
(626–627). On a common shared bordered arc, a provided whole or owned
section reads in the constant quotient with its true initial value,
its derivative, its original owner test, and the canonical whole-border
residual (616, 628).

Remaining: instantiate the real and vertical jet families together
at the high-contact upper-bound terminal, including the exact vertical
matrix readout for the lower charge. The full high-contact rank
contradiction, the low-contact branch and the overall item remain open.

For each original fixed-pair word velocity, the physical quotient
sections of the whole flag and every requested owned singleton can be
taken on the exact same raw word arc, with both the original owner
equation and the canonical derivative residual (629). This is a
simultaneous existence statement along that word arc, not yet the
substitution of its derivatives into the final high-rank comparison.
