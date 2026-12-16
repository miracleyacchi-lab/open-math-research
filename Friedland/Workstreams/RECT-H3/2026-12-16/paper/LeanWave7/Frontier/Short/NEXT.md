# Hard G59 next nonlinear-free rank test

Fix the old incident marks on the joint principal open from JointHardMarksG59.
The new hardMatrix is the actual two-strip derivative matrix in the product
of the two quotient bases, not just a matrix of the same dimensions.
Generic tests can require simultaneously:

* high: full row rank, one-dimensional kernel;
* low: full column rank, one-dimensional cokernel.

For each matched pair, define a crossed matrix C on the donor's difference
columns by first evaluating the reserved donor coefficient functionals H_y,H_z
on those columns, then feeding the two values through the verified endpoint
leak ratios and recipient quotient projections of y_reserved and z_reserved.
Every entry is polynomial in the common tilt variables with the old data
fixed. The square block test with rows high ⊕ low and columns their difference
labels is [[H,0],[C,L]]. If the high/low ranks hold, its surjectivity is
equivalent to a nonzero map ker(H) → coker(L). Thus the matched-pair
nonvanishing can be promoted to a determinant principal open without choosing
rational kernel coordinates. The actual reserved coefficient is defined on
the donor span; linear extension to the whole B/C vector space is valid
because the donor relation's derivative lies in the old donor span.

After imposing all such principal opens, the true eta-dependent Jacobian
still needs the global registration proof: local normalized and owner columns
can remain fixed; moved-edge old C/B columns are linear pencils in eta.
For each donor, combine the entire high relation, including its old-arm
eliminations. At eta=0 it vanishes exactly; at eta≠0 its derivative lands only
at the matched low row, by the reserved-edge restriction. Then
DonorG59.repair_by_donors transfers these recovered low residuals into a
single nonzero eta point. Do not assume the shifts of unrelated columns are
combinations of the recovered rows: the packet limit theorem avoids that.
