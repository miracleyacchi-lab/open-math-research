# FOUR / positive odd residual: compact widths

These Lean results are about the remaining paired construction; they
do not assert that the associated evaluation determinants are nonzero.
Write k,l,m,D,δ for the data of Paired, with m=b+D. The hypotheses
actually needed are all the fields of PairData. Put d=D+2 and q=⌊m/l⌋.

### Room on both sides

Multiplying 2δ+l≤3D+3 by k and eliminating kl=md+δ gives

    (2k+1)δ ≤ (2D+1)(k−d).

Since k≥D+3 and δ>0 this implies k>d+δ; in particular the manuscript's
separate k=D+3 case cannot occur. It also gives m≥l+4. Substitution in
the same product identity gives

    (m+1)+d(l+1) < k(l+1).

Consequently an ordinary opposite-direction bin of *any* width at
most ⌊(m+1)/(l+1)⌋+2, including either of the two possible direct
bins, leaves at least d slots out of k+1. This removes the requirement
to rotate a special narrow direct bin to the nonmoving projection
for this room estimate. No rank statement is inferred from room alone.

The remainder v=m mod l is positive because otherwise l divides δ.
For q=1 we have v≥2δ. For q=2, m<3l and δ<l imply k≤3d; insertion into
k(l−d)=(2D+1)d+δ gives 2l≥3D+3 and hence l≥2δ. These are sufficient
cardinalities for selecting the twins in the respective test groups.

### Compact derivative blocks

The d full bins have padded widths
W_j=⌊(j+1)m/l⌋−⌊jm/l⌋+1 in {q+1,q+2}; the final cut is at column k−1.
Use the first D as derivative blocks. Put
P_j=2j if q=1, P_j=⌊jm/l⌋ otherwise. Then the number of retained
positions in block j is P_{j+1}−P_j=max(2,W_j−1). The initial
coordinate count e=m−δ−D−P_D is at least 2q+2. Indeed for q≥2 use
P_D+2q≤k−1, and for q=1 use k>d+δ. After the initial coordinates,
place one omitted marker after each block. The final position is exactly
m−δ. Each marker has a full guard for the two direct bin polynomials.
These assertions are exact also when intermediate cuts are integral.

### Nonempty does not mean unproved by every route

The strict format (4,10,20) has expected rank 25 and belongs to Paired
with D=2,k=l=7,δ=1. The declaration paired_example checks these facts by
Lean reduction, not by external arithmetic. It does not decide GridSpan.
