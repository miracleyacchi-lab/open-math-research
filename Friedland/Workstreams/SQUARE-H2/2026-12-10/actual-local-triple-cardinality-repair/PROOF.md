# Actual local matrix and triple chart repairs

Target: `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2`. Base: `0b34d5e6bda96d3945c4ee3636e98c23d47a4406`. The old round-13 diagnostic was run on 323aeef806a1c33c64ca1563049d90cacb6d5994.

1. ActualLocalMatrixBridge: normalize the association of the four factors in the cross-column evaluation identity, and evaluate the zero function pointwise in the concluding argument. Remove the reported unused simp argument. No change to the determinant hypothesis.
2. TripleGroupZRank: after substituting the matching index, simplify both the conditional bound and reflexive equality, not just the first conditional rewrite.
3. TripleGroupYPivot: prove the exact cardinality formula for an arbitrary abstract Pattern independently. The formula counts the old parameters, the coefficients for each deficient row, and the remaining free coordinates after eliminating bad.card*p columns. Use that lemma in covers rather than unfolding the concrete choice-built pattern during cardinality elaboration. Remove redundant simp arguments reported by strict lint.

The public theorem statements and hypotheses are unchanged. No sorry, new axioms, native_decide, or weakened checker are introduced. These are source repairs, not verified completion of the general square theorem.

Prior evidence: https://github.com/miracleyacchi-lab/open-math-research/actions/runs/48482064911/job/148934577840 and https://github.com/miracleyacchi-lab/open-math-research/actions/runs/48482064911/job/148934578008. Prior schedule integration: ../even-schedule-realization/PROOF.md.
