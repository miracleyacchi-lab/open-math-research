# Literal 8 x 9 x 9 exception: exact GF(1009) port

Reuse the existing even-grouped-closure/reduced.py (blob e13c31e02f8a5f373fbbc59a58bc3743e18fb6b9) at its exact original seeds with NumPy 2.3.5. The original own counts are [6,7,7,7], outgoing group sizes [(3,3),(3,2),(2,2),()]. The four original local coefficient inputs are unchanged, including normalized coordinate units for own marks, outgoing sender vectors, nonown long factors and distinct receiver slopes. Each local witness is specialized independently in the SAME global layout, as in the paper. Group ID is its first point; scale is the original within-group index.

Instead of the reduced conormal rank alone, construct the actual full local 162-column equation matrices, with 174,188,184,180 rows respectively. Select 162 independent rows in GF(1009) and independently replay fraction-free modular elimination on the transposed selected minor. All four upper triangular outputs have nonzero diagonal. Python NumPy exact modular computation and connector JavaScript independent modular reconstruction of the same original coefficients both succeed. Original NumPy block SHA256:
- f0b8a4207cc91a47c15ac89529db8192b14faae9b59354ee79bdc98c40f7257f
- f66d9c3fb299f4cae0116ea3a2829f11f30949ce03ede990662de5d43c8120a8
- 93c846d2db43e327865901979639a2dcd6493c18dcd224d7d77e9628ffc99832
- 2519bab47d06dce5378d1f7709315c2e39746b708ced7f15eea0e206d0f445d7

CompactElimination1009 reuses the existing proven-method modulus-101 script with the prime changed to 1009. EvenLiteralCertificate defines executable integer entries, exact row/column transport, and actual global polynomial specialization; its local_surj theorem uses the checked integer minor, and bounded_of_certificates uses common-factor assembly and bounded integer grid. EvenLiteral89 contains the actual factor arrays, selected columns and pivot traces; square_9 is the intended exact theorem with no numerical rank hypothesis. All three are uncompiled source candidates, not verified Lean results.

The full local approach is useful for the nine literal common-tuple cases and small normalized cases. For large normalized widths use the existing reduced conormal basis for practical verification rather than building the full dense local matrix. The remaining 46 exception formats are not Lean-ported by this commit. No official proof submitted.
