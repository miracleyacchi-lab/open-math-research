# Integer augmentation of the V.4 ordered-pair residual rank certificate

This is an exact general linear-algebra reduction, not a completed Lean proof.
It eliminates the need to lift the rational kernel bases J and F themselves.
Use with the separately saved fixed actual GF1009 certificates, not arbitrary
unverified rank assumptions.

Let N be the number of ordinary SOURCE points, D the ambient dimension a*m
of a RECEIVING column block, P=D-G its number of independent ordinary and
fixed-mark product rows, U=(a-6)(n-s) the number of free source cells,
delta=N-U, and H the number of velocity / exclusive-arm correction columns.
For each actual ordered pair form INTEGER matrices:
* A0 of shape N×U, with integer product entries from the source free cells;
* B of shape P×D, receiver ordinary and fixed-mark product rows;
* C_l of shape N×D (l in Fin H), the raw actual ordinary velocities and
  exclusive-arm precomposition changes.
For an ordinary source point x_i⊗y_i and receiving B basis f_u,
C_l is supported in row i, with vector x_i⊗f_u.
For a same-block A velocity, C_l is supported in row i with vector e_w⊗y_i.
For an exclusive source cell (i,j) with owner v, C_l is the outer product
of the source actual product column A[:,i*n+j] and e_v⊗f_u.
The additional target-mark A arm uses exactly the same source column
and e_w⊗f_0 when the receiver mark row is v and w!=v.
These are integer polynomials in the literal product factor coordinates.

Define the linear map T from the direct sum of matrices X in U×D,
matrices Y in N×P and scalars lambda in Fin H to N×D by
  T(X,Y,lambda) = A0*X + Y*B + sum_l lambda_l*C_l.
This is a single INTEGER coefficient matrix in the coordinate bases.
Do not materialize it: many columns lie in sparse structured blocks.

## Lemma (valid over any field K)

Suppose A0 has full column rank, B has full row rank. Suppose J is a
delta×N full-row-rank matrix with J*A0=0; F is a G×D full-row-rank
matrix with B*F^T=0. Suppose the matrices J*C_l*F^T span all delta×G
matrices (equivalently the original local residual row matrix has
full column rank delta*G). Then T is surjective.

Proof. Let R be any N×D matrix. Choose lambda such that
sum_l lambda_l J*C_l*F^T = J*R*F^T; put R0=R-sum_l lambda_l*C_l.
We have J*R0*F^T=0. Since A0 has full column rank U and J has full
row rank N-U, and J*A0=0, ker J = image A0. Apply this to each column
of R0*F^T and choose X0 of shape U×G with A0*X0=R0*F^T.
Since F has full row rank, its vector map is onto; choosing a
preimage of each row of X0 gives X of shape U×D with X*F^T=X0.
Thus (R0-A0*X)*F^T=0. Every row of the latter difference lies in
ker F. Since the P=D-G independent rows of B are in ker F,
their row span equals ker F. Choose Y (N×P) row by row with
Y*B=R0-A0*X. Then T(X,Y,lambda)=R as required.
This also covers U=0 or delta=0 or G=0, using empty spaces.

## Exact characteristic-zero transfer

Over ZMod(1009), certify A0 and B rank from their fixed selected
square pivot submatrices, J,F rank and annihilation, and rank of
the local residual M using the saved literal pivot rows / a
modular right inverse. The correction rows computed in original
V24 are exactly flatten(J*C_l*F^T), by bilinearity of matrix products.
Thus the lemma proves T is surjective over ZMod1009. The actual
coefficient matrix of T is integer and mod reduction of this
matrix is precisely the same T above (all its entries are integer
polynomials in the fixed coordinates). Existing formal theorem
RectangularH3.int_matrix_surjective_of_mod (from ModularLift.lean,
blob ae881bda890306973a2fff1b43df0f717c8c2133 at 8fccd8db...)
would lift this to surjectivity of the SAME T over C, with no
need to construct rational J,F or rational inverse matrices over C.

Taking the quotient by the true receiver product rows B in complex
space, and using T onto, solves every actual ordered-pair interpolation
residual: A0*X sets arbitrary free-cell values (in the receiving
ambient space and then quotient), Y*B vanishes in the true receiver
quotient, and C_l represent precisely the actual physical velocities
and exclusive arm changes. The independent actual full radial lists
and A0 columns lift separately from their integer pivot minors.
This yields the original V24 §7.64--7.65 local interpolation operator
onto over C. Common-open and actual derivative assembly still require
the exact formal marked-bank type and proof. No theorem is closed
merely by this reduction.

## Lean implementation plan

- Prove the above generic lemma once in Matrix.mulVec coordinates or
  finite-dimensional linear maps; use exact kernel/range dimension
  and choices of preimages, not a giant unfolded matrix product.
- Define T as a sparse coefficient matrix indexed by
  (N×D) and (U×D) ⊕ (N×P) ⊕ H, prove its map agrees with the formula.
- Prove all reductions use literal integer polynomial entries.
- Provide actual modular right inverses for A0 selected rows, B selected
  columns, and M selected rows. Identity entries can be split into
  small finite chunks; no native_decide or external result as axiom.
- Local full-rank certificate largest square degree 435, not N*D<=7800.
- Convert T onto to the existing marked record derivative bank
  (Paper721ActualWholeAliasedBank1753). Then use V24Six1132.use319
  and the exact remaining row table. Until those formal steps and
  strict compile + axiom audit + independent K pass, all this is only
  a mathematical/implementation bridge.
