# NEAR12 §1: exact pure-split packet routing in Lean

This is a paper-derived implementation for the lower side of smallWide
(official H3 proof row 4). It concerns the **pure split** option of
NEAR12 §1, not all of smallWide.

- NearToken131 proves the actual incidence rule. At core evaluation v,
  choose the d smallest other core indices j; the donor token is
  min(v,j). Its multiplicity is d+k-1-2*i in a zero-tail packet of
  size k. This proves why the two distinguished packets (sizes d+1 and
  d+2) produce the even and odd weights in [2,2d+1].
- NearCoin131 proves the complete interior subset-sum interval. Token
  subsets are indexed by physical token occurrences, never by numeric
  weights that might repeat. Starting with the distinguished packets,
  every remaining token of weight at most 3*d can be added without
  breaking coverage. This proof does not enumerate donor masks.
- NearPacketSizes131 constructs the actual balanced partition from
  NEAR12 (2). The remaining mass z is divided into z/(d+1) packets of
  sizes between d+1 and min(w,2*d+1), also when z=0.
- NearDonor131 combines the preceding arguments into the two actual
  complementary deliveries y and total-y. Its scope starts after the
  paper's stipulated scalar inequalities.
- NearGenuineToken131 connects the token indices with the existing
  actual packet ladder, not with substitute free derivative rows.
  Each colored product lies in the same genuine coreSpace.
  The exact decoder predicate is equivalent to the range of the actual
  earliest-column embedding. The
  required quotient/pivot/Spark conditions are precisely those of
  packet_plain_all97.
- NearLoad131 and NearSlots131 formalize the receiver's opposite-order
  assignment and exact capacity inequality. Each packet is installed
  by an explicit permutation, whose inverse gives distinct real slots
  for its non-padding labels; the trace records the exact loads.

Still not compiled as one theorem: the global selector covering the
whole NEAR12 region, realizability of every global shared receiver
layout with the required pivots, and the final collective lift through
the receiver and tangent rank. The older NEAR12 coverage table is
not a Lean certificate for those obligations. No official submission.
