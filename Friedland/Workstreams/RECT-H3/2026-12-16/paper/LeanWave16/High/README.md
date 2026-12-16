# FORTYEIGHT: balanced owners, actual diagonal growth and mixed exit

Sources: FORTYEIGHT §§3–4 at 58927f725f961e631b70391e5c009c50cb93fe14
and MIXED_GROWTH §§1–4 at b505b83240697dd4a9fd9153709471ad18f56122;
integrated paper 406860f29b06ae98dba887dbedf753496ea0803d.
No changes to earlier verified modules. Lean 4.33.1, mathlib
0df444a360eaa60ab8c11dca51a86af692955474; compiled with
-j1 -M3000 -DwarningAsError=true. Logs give named axiom audits; these
are not independent kernel rechecks. SHA256SUMS covers sources and logs.

## Import order

All names in the following lists have prefix FortyEight. Place the prior
ContactOpen, PlateauEndpoint, and FortyEightProducts closures on LEAN_PATH.
Build in order with `lean -j1 -M3000 -DwarningAsError=true -o X.olean X.lean`
for each module X, keeping all new oleans on LEAN_PATH too.

1. OwnerProjector, OwnerWitness, OwnerGeneric, OwnerElim, OwnerCuts,
   OwnerLabels, OwnerBalance, StrictOwner.
2. MixedExit, GrowthStep, GrowthMinimum, GrowthIterate.
3. Uniform, Probability, Support, MixedProducts, EvaluateCode.

## M: proved statements

* strict_owner_products gives a balanced bijection of the **actual** r
  labels to owner slots for every strict H3 input over any infinite field.
  With q=floor(E/b), quota q or q+1, the first marks admit a common
  nonempty principal open on which the r radial products are independent,
  the owner annihilators have the stated dimensions, and simultaneously
  for all tuple lengths, ordered distinct column choices and correlated
  cuts, the common-variable product rank satisfies the positive-part
  count B'_m ≥ (B_m − B_{m−1} Σ h'_i)₊. Polynomial projectors and a
  single constant auxiliary slice avoid any genericity of the cuts.
* MIXED_GROWTH (5),(6): a minimizing subspace exists, including the zero
  case. The same subspace yields growth ≤ dⁿv in expectation for the
  actual bⁿ ordered tuples, even for singular multipliers. Rank increments
  are proved by rank-nullity and submodule multiplication in any commutative
  finite-dimensional algebra over a field. No independent geometry is assumed.
* Exact uniformity on distinct tuples; π ≥ 1 − n(n−1)/(2b). The support
  correction scales the loss nS/b by the fraction of the code retained.
  An actual word attaining the full support exists over an infinite field;
  evaluation on any supported subset is bounded above by actual tuple
  rank, even when the word vanishes elsewhere.

## M: conditional implications, not a completed H3 witness

mixed_product_exit proves impossibility of a successful mixed ε-test from
a column-rank budget, a cut-product rank estimate and a local lower estimate
on supported, nonowner evaluations. This proves the minimization, ordered
tuple iteration, distinct averaging and numerical contradiction, not that
a defective tensor always supplies these inputs. The scale may be a².
No comparison uses approximate roots or numerical sampling.

## O: remaining global work

Derive the balanced code, supported trace bound, survivor evaluation estimate
(8) uniformly in moving cuts, and column-rank budget from the actual defect
geometry. Certify the interval comparisons and cover, including non-mixed
exits. The modules do not establish largeFirst, unconditional PaperInputs
or official H3. This branch has not claimed independent kernel replay.

## Additional checked modules, in build order

4. OwnerLoss, ActualExit. Each owner-label loss is counted exactly once.
   actual_exit applies the mixed contradiction to the diagonal spaces
   obtained by evaluating actual cut forms. MixedData names three remaining
   hypotheses: support trace for every subcode, evaluation (8) on sets
   outside the selected owners, and a total column-rank budget. Neither the
   total ordered moment nor distinct-tuple uniformity is a hypothesis.
5. CutBox. box_product deduces the required product bound from uncut
   lists simultaneously for all q₀ ≤ q and a₋ ≤ a, using the same marks.
6. OwnerExit. strict_no_mixed gives for any strict H3 input a balanced
   ownership and a nonempty principal open of first marks where no
   MixedData can pass a MixedTest, simultaneously for every choice of
   permitted smaller box, tuple length, cuts and evaluation code. This
   implication is not the assertion that every defect supplies such data.
