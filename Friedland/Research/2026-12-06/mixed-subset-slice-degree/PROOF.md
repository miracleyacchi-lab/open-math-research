# Mixed-arm subset degrees and marked-slice transfer

2026-12-06 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical OPEN. M: paper all-dimensional transfer and degree inequalities; conditional minimal-counterexample test. C: executed exact integer, modular and symbolic tests. Lean P. Start ledger 2e1a05117651306ab9965369f3c244ea358dad08, source blob 10df24fcdb1eb7ac3d97c3a6226adbfb7c696128, fixed source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read workflow/verification, prior marked-slice induction proof 7d77e5fd3ceb4c54dc42326860ca4b79c6c680fe and repeated pure-arm degree toll 0c2a60cfce5951fee7c3f8520b1c499f5770d765. The strongest manual pure_budget.cpp returned 404 at its fixed proof commit; comparison below is only with the previous marked-slice DP. No complete archive or literature-priority audit.

## General theorem

Let three complex spaces have dimensions n_1,n_2,n_3 >=2. Let W be the span of t generic old full Segre tangents, t>=max(n_i), and take an independent generic new triple x. Its pure arm U_j varies the jth factor with the other two new factors fixed. For J subset of F={1,2,3}, let H_J=W+sum_(j in J) U_j, g_J=dim H_J-dim W, delta0=N-dim W, delta_J=delta0-g_J. E_n(J) is the primitive homogeneous exterior degree of H_J in the NEW nth factor; D_n(J) is the common degree in each of the t OLD nth factors. Degrees of a space and its conormal agree. All other factor coordinates can be taken in a function field when computing one degree. Let L_k be the entire slice with new kth factor fixed.

For distinct n,j,k with j in J set deltaS=N-dim(H_J+L_k). Then

  0 <= delta_J-deltaS <= (n_n-2) E_n(J).  (1)

Proof: choose a basis of the j-space from old marked factors, possible since t>=n_j. For each chosen mark i the arm S_i with old j-factor, new kth factor and free nth factor is constant in new nth variable z. Their sum is L_k. H_J contains its direction with z by U_j, and with old z_i by the old kth tangent arm. These directions are generically independent. Each gain from adding S_i is <=n_n-2. For constant S, deg M >= deg(M intersect S)+deg(M+S): the component of the primitive exterior tuple with exactly dim(M intersect S) factors in S is nonzero, and in adapted coordinates equals a polynomial multiple of the tensor product of primitive tuples for intersection and quotient. This product is primitive over the polynomial UFD. When the gain is positive, M intersect S_i is proper and contains the moving z line. Degree zero would give a constant proper subspace containing a generic vector of the nth space, impossible. Each positive gain consumes at least one unit of E_n(J); sum the gains. No nc-rank or smaller-rank hypothesis for (1).

Simultaneously for all J and n, with q=g_F and lambda_n=g_{ {n} }:

  D_n(F)<=D_n(J)<=D_n(empty),
  0<=E_n(J)<=g_J-1_(n in J)*lambda_n,
  t D_n(J)+E_n(J)+delta_J == 0 mod n_n.  (2)

First inequality: added arms are constant in OLD variables. Upper E: choose independent constant basis of W (and U_n if present), then g_J-lambda_n moving columns if n present, otherwise g_J moving columns, each homogeneous linear in z. Their wedge has at most that degree, and primitive division cannot increase it. Center congruence: the primitive conormal exterior tuple is SL_n equivariant by primitive uniqueness and absence of nontrivial characters (elementary unipotents generate). Center zeta I acts on exterior^delta_J dual by zeta^(-delta_J), whereas simultaneous scaling of all old and new nth factors gives zeta^(tD+E). Old-label permutation symmetry supplies common D. This gives (2) including the zero degree convention at full ambient.

For J'=J union {j}, j not in J, wedging enough independent new columns with the previous primitive tuple yields

  E_n(J') <= E_n(J)+(g_J'-g_J) if j!=n,
  E_n(J') <= E_n(J) if j=n.  (3)

The new columns are homogeneous linear or constant respectively. Thus E_n(J)>=D_n(F)-(q-g_J), since full-label symmetry gives E_n(F)=D_n(F). If J=F minus {n}, E_n(J)>=D_n(F) (last arm constant).

If W+L_k fills, (1) gives delta_J<=(n_n-2)E_n(J) for j in J, distinct n,j,k. For singleton J={j} this implies delta0<=(n_n-1)lambda_j. For pair J={n,j}, p=g_J, it gives

  delta0 <= (n_n-1)p-(n_n-2)lambda_n,
  delta0 <= (n_j-1)p-(n_j-2)lambda_j.  (4)

In dimension 2 the undivided inequality forces delta_J=0. If W is proper, the generic new radial line is outside W because rank-one tensors span ambient. All three arm images contain this line, so

  max(lambda_n,lambda_j,q-lambda_k+1)<=p<=min(q,lambda_n+lambda_j-1).

The slice-filling premise is satisfied when t old projected full tangents already reach the proved generic rank of the quotient by the new kth factor (decrement kth dimension). In particular use preceding nonlargest-axis decrement in a minimal counterexample. No assumption of generic rank for the original format. Surviving integer profiles are not geometric defects.

## Relaxed integer test and executed checks

Previous marked-slice DP mode4 is baseline. At positive transition t=m-1, e=md-rho_m, mu=e-e_prev, q=d-mu, delta0=delta_m+q. Current least feasible degree dl_n lower bounds D_n(F). Maximum oldhi_n is obtained from old center congruence and prior degree cap s_n-ceil(e_prev/(t-n_n)), s_n=d-n_n; if t=n_n use e_prev=0 and cap s_n. True old degrees lie in this interval. For each singleton gain v test (2) with D_n(J) in [dl_n,oldhi_n] and E_n(J) in [max(0,dl_n-(q-v)),v], upper 0 for n in J; increase lower via (1) when smaller quotient filled. Max feasible singleton gains must sum >=q+2. Mode8 further tests existence of each pair gain p in rank interval, (4) and (2)-(3). Pair checks independent, do not enforce triple compatibility or same degrees across different subsets. True defect histories survive. DP keeps minimum previous mu per e since subsequent tests depend on e_prev/current mu and previous mu only via strict increment. This uses prior paper curvature/Hessian/degree caps, not a new audit of them.

Executed g++ -O3 -std=c++17 audit.cpp -o audit; ./audit 7 10 20 1; ./audit 12 18 40 0; ./audit 12 18 40 1. Final 2199 compared nonboundary formats a5..12,b<=18,c<=40,35 excluded. Conditional baseline 88 zero caps,sum121930; singleton180 zero (+92),1723 improved,sum85959; pair181 zero (+1),38 further improved,sum85648. Pair-only (7,16,17) cap34->17->0; original GF3 tangent rank1904/1904 at r51 seed61206 independently (prior bit-plane elimination). Only minimal-counterexample exclusions, not newly unknown solved forms; not strongest-all-method comparison.

Executed python verify.py: GF10007/GF10009,40 positive-old-corank configurations,1080 rank inequalities,6960 literal star additions,126 exact specialized-line primitive degrees (six symbolic configurations using polynomial row reduction and Smith maximal-minor divisors),216 degree-edge inequalities,280 positive mixed-corank slice saturations. Not identification of specialized degrees with generic multivariate degrees. No floating ranks. No local Lean/lake, geometry formalization or official checker. Two arithmetic helper candidates only. Prior MarkedSliceInductionArithmetic CI47550781778/job145769745921 completed success, pinned/build/kernel/axiom/report steps passed. Next integrate actual subset degree states with strongest repeated-pure-arm chain, enforce common triple consistency, eliminate all remaining histories or find general full-rank construction. Original OPEN.

Sources: https://arxiv.org/abs/0805.3777 ; https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; preceding shared proofs.
