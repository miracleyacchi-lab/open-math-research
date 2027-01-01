# Exact common-extra-rate obstruction for one nonowner control construction
2027-01-02 JST. Negative result ONLY for the particular common-rate control chart below; NOT a Segre secant defect or general nonowner obstruction. Records why the earlier p=2 variable-rate control proof cannot simply impose common rates for reciprocal duality.

Take nonowner control model of p2/p3 proof, p=2, L odd, m=L+2, top A diagonal entries a_h, source extra rate same M for all families. Actual lambda=t² polynomial derivative and owner Vandermonde transform. Top recurrence per family h:
 c_{h,j+2}=M c_{h,j}+nu a_h c_{h,j+1}
with nu=epsilon−1!=0. Its two modal roots alpha_h,beta_h satisfy alpha_h beta_h=−M=b common (nonzero). Assume generic distinct roots, all alpha distinct and beta distinct, no alpha-beta collision; prove singular determinant identically on this chart. Bottom output mode scalar nonzero generically, output vector same b_h∈K² for both modal roots of family h. Thus after nonzero column scalings the square observability matrix is entries b_{r,h} alpha_h^j and b_{r,h} beta_h^j, r=1,2, j=0..L−1. Generic b_{1,h} nonzero, scale both columns by it; let D diag(b_{2,h}/b_{1,h}).

Let V_+=Vandermonde (alpha_h^j), V_−=(beta_h^j), both invertible, dimensions L. Kernel equations
 V_+ c + V_− e=0,
 V_+ D c + V_− D e=0.
Eliminate c=−M0 e with M0=V_+^{-1}V_−. Remaining square matrix [M0,D]=M0D−DM0. Lagrange interpolation at beta_h gives
  (M0)_{i,h}=P(beta_h)/[(beta_h−alpha_i)P'(alpha_i)],
  P(z)=prod_i(z−alpha_i).
Since beta_h=b/alpha_h, denominator beta_h−alpha_i=(b−alpha_i alpha_h)/alpha_h. Hence M0 is nonzero invertible diagonal row/column scaling of symmetric matrix C_{i,h}=1/(b−alpha_i alpha_h). Diagonal matrices commute with D, so [M0,D] is same nonzero diagonal scaling of [C,D]. But C symmetric ⇒ [C,D] skew-symmetric, and odd L gives determinant0 in characteristic0. Thus actual control observability always singular in this chart. Polynomial degeneracy persists on generic closure; no physical generic rank proof may assume otherwise.

The theorem with variable extra rates M_h=a_h² μ0 escapes this obstruction, and the distinct common-rate divided-difference packet construction with row-dependent receiver rate singular pivots also not covered by this restriction. No claim all common-rate Cauchy matrices or actual Segre secants defective.
