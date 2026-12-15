# Mixed Hessian rectangle with independent projection budgets

In MIXED_HESSIAN of the previous fixed package, the necessary inequality (M) remains valid when the two rectangle sizes satisfy only
\[
 x\le n_1,\qquad y\le n_2,\qquad x+y\le m ,
\]
in place of \(x\le n_1,\ x+y\le n_2\). Here \(n_j=\dim\pi_jJ_i\) and \(m=\dim J_i\). All other conditions on \(e\), the old-pair auxiliary submersion and dimensions are unchanged.

Only the independence witness for the symmetric products changes. Put \(K=\ker(\pi_2|_{J_i})\), of dimension \(m-n_2\); \(\pi_1\) is injective on \(K\). Choose \(V_1\) of dimension \(x\) with injective first projection and containing a subspace of \(K\) of dimension \(\min(x,m-n_2)\). Such an extension exists since \(x\le n_1\). Then \(\dim\pi_2V_1=\max(0,x-m+n_2)\). In the second projection choose \(y\) independent directions modulo \(\pi_2V_1\): there is room by \(y\le n_2\) and \(x+y\le m\). Lift them to \(V_2\). Reducing the symmetric products modulo \(\pi_2V_1\) on the second axis leaves a basis of \(xy\) independent products. This shows the maximal rank \(xy\) at one point of the product of Grassmannians, hence on a nonempty open of general pairs \((V_1,V_2)\) in \(J_i\). The orbit-free dimension count thus keeps the full fiber parameters \(x(m-x)+y(m-y)\) from MIXED_HESSIAN. Its remaining incidence proof is unchanged. This is a more flexible necessary inequality, not a separate all-dimension exclusion.
