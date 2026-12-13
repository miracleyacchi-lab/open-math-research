# Eliminating private coordinates without a core basis

Use the literal order of CompleteCoverage and the profiles of DiagonalStack.Frozen. All arithmetic in this note is in the field of order 1009. Use the original integer factors, coordinate marks and diagonal multipliers. Nothing in the new reduction requires a replacement of a factor.

## One local calculation

Let $v$ be the unknown core vector, $C$ the core equations, and $W_b$ the diagonal matrix whose entries are the prescribed multipliers on the first-axis slices in head $b$. The earlier move lemma takes an annihilator to a solution of
$$
 C v=0,\qquad B_b z_b+E_b W_b v=0.
$$
Here $z_b$ denotes the already scaled private coordinates. In each matrix the private columns precede the core columns. Row ordering is the original order of leCode. For $(a,m)=(9,217),(13,36)$ multiply each local row numbered $i$ starting at zero by $i+1$. For $(11,441)$ multiply it by $i+2$. Otherwise leave it unchanged. The matrices $B_b,E_b$ include this row multiplication. Any solution of the original equations still solves the weighted equations. This direction needs no division by the row weights.

Define $N_b=B_b^{\mathsf T}B_b$ and suppose it is invertible. Multiplying the local equation on the left by $N_b^{-1}B_b^{\mathsf T}$ recovers $z_b$ from $W_b v$. Substitution gives
$$
 R_bW_bv=0,\qquad
 R_b=E_b-B_bN_b^{-1}(B_b^{\mathsf T}E_b).
$$
In particular $v=0$ forces each $z_b=0$. There is no use of positivity of a quadratic form over a finite field.

## One common matrix

The displayed equations imply $Gv=0$, where
$$
 G=C^{\mathsf T}C+\sum_b W_b E_b^{\mathsf T} R_b W_b.
$$
It suffices that $G$ is invertible. Then all the original private coordinates vanish by nonvanishing of the multipliers. The earlier joint-kernel lemma and polynomial gluing give the actual bounded-grid witness. The test is sufficient. A singular $G$ alone would not disprove the underlying claim.

The unweighted tests for the three special profiles above were singular. The specified row weights give invertible matrices in all 107 cases. This change affects only the intermediate elimination. The 90 profiles remaining after Trim use 2202 heads. Heads with equal residue modulo the number of templates have the same $B,E,R$. For every template replace the sum of its contributions at $(i,j)$ by
$$
 (E^{\mathsf T}R)_{ij}\sum_{b\text{ of this template}}(W_b)_{ii}(W_b)_{jj}.
$$
The number of private normal matrices in the remaining test is 265. There are also 90 common matrices. The maximum orders are 920 and 1863 respectively.

## Numerical replay and formal scope

Place gram.py beside the previous verify107.py, inputs.json and SquareNew.lean. Run with NumPy and assertions enabled. The program computes inverses by recursive block elimination with a pivoting fallback. It checks every inverse by multiplication against the identity. It uses binary64 arrays for integer dot products. The inputs to each matrix product are reduced residues and the program checks the inner-dimension bound $n\,1009^2<2^{52}$. The initial factors and the short outer products are also integers in the exact range. verify107.py and slices.py provide independent checks using integer arrays and a smaller core dimension.

Gram.lean proves the implication from the actual matrix tests through the original geometry to the exact square H2. GramAudit prints the premises. The numerical replay of the tests is external to Lean. This distinction matters for the official proof checker.

## Checking products directly

Repeat.lean establishes periodicity of the local matrices, proves the aggregation formula for their sum, and replaces each determinant and inverse by a right-inverse equation. The theorem products_iff works in both directions. With $P$ the candidate inverse for a private normal matrix $B^{\mathsf T}B$, the matrix used in the common test is formed from
$$E^{\mathsf T}\big(E-BP(B^{\mathsf T}E)\big).$$
No formal inverse need be evaluated to construct the data for this test.

For a product $AX=Y$ of square matrices in the field of order 1009, put the residues of the coordinates of each row of $X$ into a natural number using base $2^{39}$. For row $i$, accumulate the packed row of $-Y$ plus the sum of packed rows of $X$ multiplied by their coefficients in row $i$ of $A$. The digit bound for order at most 2048 is $1008+2048\cdot1008^2<2^{39}$. Write $z$ for the resulting natural number and $M$ for the word with each digit $2^{29}-1$. The checker asks for the exact equality
$$z=1009\left(\left\lfloor z/1009\right\rfloor\mathbin{\mathrm{AND}} M\right).$$
Each digit of the masked quotient is less than $2^{29}$, so this multiplication also causes no carries. Digitwise comparison implies $AX=Y$. Friedland.Word.Multiplication.sound uses this implication and needs no probabilistic check. The Python replay computes these same digits by exact-range dot products, packs them and verifies the integer equality. The separate proof obligations are to produce the inverses in Lean and to prove the test equalities there for the chosen matrices.

## Reproduction

Compile Gram, GramAudit, Repeat, RepeatAudit, Product1009, RowProducts and RowAudit after the previous Trim development and the frozen profiles. The order bound in RowProducts is checked by kernel reduction for every original profile. Theorem exact_of_rows uses AllRows, which quantifies over the 90 remaining indices. Its statement does not assert AllRows.

Place packed_replay.py with gram.py, pending.csv from the preceding trimmed-binary directory, verify107.py, inputs.json and SquareNew.lean. Run `OPENBLAS_NUM_THREADS=1 python3 -B packed_replay.py`. The run recorded in packed-results.txt passed 355 products and 133218 rows. Only the numerical equalities were replayed in Python. For a profile-dependent application of the square proof, see Trim.for_width and Trim.interval in RepeatAudit.
