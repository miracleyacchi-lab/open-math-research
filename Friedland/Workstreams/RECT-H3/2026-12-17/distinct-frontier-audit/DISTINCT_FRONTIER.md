# RECT-H3 — exact ordered distinct-group frontier audit
2026-12-17 JST. Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
This is a finite auxiliary paper-certificate audit, not a new Lean proof or
an unconditional H3 conclusion. It preserves the fixed paper, earlier
verified sources, and the 7,995 third-gap GridSpan transport cases.

## Exact monotonicity for distinct ordered groups (LOWER34 §1)
Fix p,k,n,s,m,t, with source marks on first indices 1..s and target marks
on s+1..s+t, and let N=pn-H-s and M=pm-G-t. All coefficients beta_h are
in the target annihilator of the target marks and M target products.
They obey the source-product tangency and the exterior/private equations
in LOWER34 §1, written on ambient dual representatives. For distinct
groups the two independent lists of unmarked products are separate.

Suppose this ordered test is injective at H0<=H and G0>=G. Then N0>=N
and M0<=M. Choose a valid configuration witnessing the injective stronger
test; delete N0-N source unmarked products (independence persists), and
extend the target list by M-M0 products independent modulo its current
span. Such products exist because decomposable coordinate tensors span
the ambient vector space, and M+t<=pm. The smaller-system target
annihilator is contained in the original target annihilator. Any solution
for the smaller system extends by zero at deleted source positions,
satisfying every stronger-system equation: the individual tangency
conditions on retained source owners and all exterior/private weighted
sums agree exactly; new zero coefficients give zero tangency. Thus it is
zero. The independent product ranks and injectivity are open conditions
on the irreducible parameter space; a witness implies a nonempty open,
hence the generic ordered test is injective. No such monotonicity is
claimed for self tests, where source and target products are coupled.
No change of p,k,n,s,m,t or marks is permitted.

## Classification and independent replay
Fixed lower34.mjs: commit 406860f29b06ae98dba887dbedf753496ea0803d,
blob b9e152097085ec845fb25d348b1c62c8a8ae76d7,
SHA256 dfd42348a16a33afc6cba03fa8c46c9321901154a0e9e23df16439bd556a2a84.
Inherited exact classifier from audit-19 at
70d429786615c9bb1b88f882c7bf78407f3e3e89. It reconstructs the 2,343
ordered pair keys, reproduces 1,582 audit19 and 18 audit20 removals,
150 isolation + 4 one-dimensional + 28 explicit self cases from audit22,
and 561 residual distinct-group cases. The tried additional simple
marked-row isolation test finds no new distinct residuals.
The monotonicity frontier has exactly 324 representative keys in 204
fixed-dimensional groups. The 237 non-maximal keys are discharged by the
proved monotonicity, not by another numeric test. The classification
reproduces byte-for-byte; SHA256
b15f946dbbac4be3f8c1678dfa27e081f8b4cf231b7dbb1f5d0c1ac05dce85ff.

All 324 representatives were independently tested over F_1009 with
actual source and target products and fixed mark coordinates, using
NumPy 2.3.5 random generator seed 202612170923. For each case verify
independence of both lists with marks, then use either the exact J-first
chart (external constraints solved before product/private constraints)
or exact tangent-first chart (owner tangency solved first, external and
private equations subsequently imposed). Choose the smaller unknown count.
For each chart, rank is computed by int64 elimination, reducing before
each elimination; no floating point arithmetic. The exterior, owner and
target chart ranks are checked at their expected maximal values. All
324 resulting matrices have full column rank; total 73,868 columns, max
570, attempts at most 2, wall time 19.992s in the local environment.
The independently checked coverage relation covers exactly 561 keys.
The minors lift to C by the nonzero integer minor criterion: the
pivot-chart denominators are units mod 1009, so clearing denominators
preserves a nonzero numerator mod 1009. The checked chart dimensions
are maximal-rank ones, therefore persist on a nonempty open over C.
This gives exact finite-paper certificates for the remaining distinct
keys in the audit22 classification. The previously accepted classification
criteria and the global geometric dependency chain have not been
independently proved by this run; no blanket full H3 audit is claimed.

## Replay
Obtain the pinned lower34.mjs, then run:
  node reclassify.mjs lower34.mjs > classification.json
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python check_distinct_frontier.py classification.json > replay.log
  cmp replay.log frontier-check.log
The output bears the classification hash and all rank receipts.
No new Lean verification, no changes to previous proof source, no
official filing. The task to convert these certificates into Lean and
complete the other geometry dependencies remains separate.
