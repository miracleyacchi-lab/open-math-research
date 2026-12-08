# Read-only review of the full-band raw control

Reviewed by `/root/uniform_proof`, 2026-12-08.
Final target: `continuation_raw_controls/verify_full_band.py`, SHA256
`2988280ef1ddf4e4070955e90191d624e2c1a5f42ec6e0bb6180b644c3d981db`.
The imported `sources/verify.py` rank/inverse implementation was also
read. No new test was run and no source was changed.

The full read-through first covered version
`a1911921202ec73949957202b8a2e43488b536b5e71396e3eedb4193610de350`.
I independently checked that the final version differs only by removing
`"raw_derivative": raw_list` from the two returned result dictionaries:
reinserting those two exact fields in memory reconstructs that earlier
SHA256. Computation, entrywise comparison, matrix hashes, and rank are
unchanged. Thus the review applies to the final compact-output version.

**Result:** the raw/predicted separation, indexing, normalization, and
rank interpretation are consistent with the literal chart.

- The source matrix consists of actual products `x_h⊗v_h` followed by
  the `q` normalization rows `F(e_alpha,sum f_i)`. Its size is exactly
  `dw`; the inverse identity is checked. The recovered annihilators
  solve this augmented system with the diagonal evaluation values
  `ell_alpha(sum f_i)`, and the derivative right-hand side uses these
  recovered values rather than inserting the predicted derivative.
- The sign in `F'_alpha(x_h,v_h)=F_alpha(x_h,S a_h)` is correct for
  the quotient representative `v_h−epsilon S a_h`. The derivative
  normalization rows are zero. Summing the output coordinates at
  `g_j` over the second-factor index evaluates at `y_*=sum f_i`.
- The finite-array reshape order is `(A,W; alpha,input_W,Y_slot)`.
  Selecting `A=q+j`, summing its `W` index, then transposing yields
  rows `(alpha,j)` and columns `(input_W,Y_slot)`, exactly as in the
  independently constructed `ell_alpha⊗(v_coefficients U_j)` matrix.
  The rational implementation performs the same contractions using
  explicit index loops, without reusing the predicted matrix.
- The annihilators are normalized to fixed diagonal evaluations,
  rather than unit evaluations. Thus these output rows differ from
  unit-pivot Grassmann coordinates only by fixed nonzero row scalings;
  the paper formula and the predicted array use that same convention.
- In each modular matrix product the summation length is at most `dw`;
  the explicit `dw(p−1)^2<2^63` check covers its unreduced `int64`
  accumulation. Elementwise modular elimination has smaller products.
  The rational path uses exact matrices and a rational rank routine.

The reported zero coefficient at the seeded `w=2,q=2,p=2,k=3`
configuration can genuinely erase one of the four product rows. A
rank-three output there is a legitimate nongeneric specialization;
it does not contradict the generic paper theorem. It should remain
recorded as `RANK_DROP`, as the code does, rather than being resampled
away. A separate explicit configuration can test the full-rank endpoint
without changing this original observation. This review does not
certify a later supplementary script or reinterpret finite controls
as an all-parameter proof.
