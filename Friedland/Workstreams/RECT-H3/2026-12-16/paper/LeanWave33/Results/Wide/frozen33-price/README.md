# Arbitrary partitions of the deficit excess

After WideSparse33, WideCost33, WideMatrixTail30, SplitGridBridge26 and
WideContactCost32, compile WideBlocks33, WidePrices33 in Lean 4.33.1.
The logs are per-module excerpts through the checked marker.

For strict H3 let R=expected, m=a−2, n=E−b, E=deficit.
Set P(u)=ceil(u(c+u)/(R−c+(a−1)u)). For *any* list of charges in [0,m]
summing to n, if their prices sum to at most b, the actual critical
SpanAt holds (mixed_prices). No congruence or finite geometry premise.
In particular P(m) floor(n/m)+P(n mod m) ≤ b suffices
(canonical_prices). This is a sufficient condition, not an automatic
inequality. The theorem does not close all PaperInputs.

Proof: a width t≥P(u) is charged p=(a−1)t−u owners. For an initial
C-coordinate block of length min(c,p), use the genuine matrix prefix.
The rest is handled by sparse_pure with precisely R−p complementary
B arms and p inherited C arms. Paid.add and Paid.repeat use the split
theorem on the actual tangent labels. Spare columns are zero-charge
matrix strips. The total owner identity gives the exact grid witness.
The optional full_charge corollary takes n=m k, b=t k+d, t>0 and
m d(m+c)≤tσ. It permits any d, and d=0 is automatic.
