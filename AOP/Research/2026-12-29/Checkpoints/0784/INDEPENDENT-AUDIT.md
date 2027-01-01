# Independent mathematical audit: arbitrary-minimum perfect four-factor second-order relay

Reviewed 2027-01-01 04:15 UTC. Source PROOF.md SHA-256 a4c8cacab92adbac9e1d265ba0658c2ceaf330727d773fbf554e799238bd31ee; original SHA256SUMS independently verified 5/5.

**Verdict:** PASS. A characteristic-zero all-rank theorem for the precise physical dimension family (d,a,b,(a−1)(b+d+a−3)), a,d,b>=2, d>=a−1. No Lean/global AOP or literature-priority claim. Both first marked dimensions and hence the minimum may grow without bound, but exact matching c is necessary for this theorem.

## Boundary and exact critical size

Put p=a−1 and K=p(d+a−3). The C space has dimension p b+K and the independent count of marks is r=d p b. Its genuine affine four-factor tangent dimension is S=d+a+b+c−3=a(b+d+a−3); thus rS=dabc=N. A perfect full witness implies all smaller ranks by deletion and all larger ranks by addition of actual marks. Derangement exists for every b>=2 (including b=2); a directed cyclic graph with indegree/outdegree a−2 exists for d>=a−1 including equality, since a−2<=d−1. For a=2 this is the empty graph; no second order is needed because the central cokernel is zero. Transposition of a,d to satisfy orientation changes the proposed matching c; it is not a claim for a fixed arbitrary c.

The A conditions are separately nonzero polynomial minors/numerators: row frames independent; own and external outsider conditions use independent row or cell coordinates; for (A), u_s−theta u_r is nonzero for independent source pair and one receiver normal not vanishing on either source. A second independent receiver row's hyperplane can avoid that difference. Clearing denominators already controlled by outsiders gives nonempty opens on the same irreducible physical A-label parameter space. Distinct beta scalars exist over characteristic zero.

## Exact central core, shared H and full kernel/cokernel

At τ=0 there are d actual D blocks. In each, p independent W marks per B row give P=⊕ P_i⊗e_i; the C marks span graph W_C of dimension p b because their U projections are distinct basis vectors. C replacement columns give the whole P⊗C. For every W mark q, its A/B tangent + P equals W: own row gets all A, and every other row gets an outsider to its codimension-one hyperplane. Thus the entire core span is exactly P⊗C+W⊗W_C, with quotient (W/P)⊗(C/W_C)=⊕_i H. External D replacement from each other cell e has an actual scalar π_i^c(u^e)≠0 and actual image h^e−h^c.

For one receiver d' and row j, the determinant (H) has precisely (d−1)p+(a−2)p=K actual vectors. Since its second list uses row i=σ^{-1}(j)≠j, the two baseline rows are distinct and setting receiver baselines zero allows all listed source marks to receive independent basis vectors of the SAME H. Within a list repeated source indices do not occur. Hence every determinant is a nonzero polynomial in the common H-label space; their product is nonzero. All actual external columns are independent modulo the core. The resulting quotient (Q) has dim p(a−2) per actual D/B pair, with the indicated incoming source differences as basis. Different physical pairs are direct summands, not required to be independent within H itself.

Modulo independent C columns each A/B tangent contributes on its own independent w mark. Its intersection with P is only P_i⊗e_i, because the other row scalars are outsiders. Removing the shared radial leaves p−1 relations per mark, realized by A replacement u_s at point r minus C replacement w_r at same row point s. These independent relations account for the entire core kernel after minimizing tangent coordinates, with no extra relation from external D columns. The resulting kernel/cokernel both have dimension d b p(a−2). The final lifting below only needs these explicit relations and exact cokernel spanning, independently of any minimal chart-basis choices.

## Actual second-order corrected directions

At τ≠0, the two source marks of a row share exactly the same moved B factor. Consequently their indicated actual A- and C-replacement difference is
R(τ)=τ Σ_d Δ_d E_d⊗u_s⊗(e_i+τβ_c e_j)⊗w_r.
At any receiving d, decompose u_s=theta u_r+Σ eta_u u_{i,u}^d using its actual independent hyperplane basis and the actual outsider u_r. The correction Q_d(τ) uses an actual source D replacement E_d and actual receiver C replacements all by the SAME original w_r; at zero it is E_d⊗u_s⊗e_i⊗w_r. Subtract τΣ Δ_d Q_d. The zero and first Taylor coefficients vanish. In degree two, expanding the products yields exactly Δ_d (β_c−β_d) E_d⊗(u_s−theta u_r)⊗e_j⊗w_r minus Δ_d Σ eta_u V^d_{i,u}⊗u^d_{i,u}⊗e_i⊗w_r. The sign and all factors in (M2) are correct.

The second term vanishes in the FULL central quotient: for any D block e=c the original w_r belongs to its own W_C, and for any e≠c the existing source exterior D replacement supplies its row-i quotient with nonzero scalar π_i^e(u_r). In either case the A-vector of the correcting receiver motion is irrelevant after quotient. Thus no hidden transfer into another cell occurs. The first term on receiver d,row j is precisely (T)=Δ_d(β_c−β_d)κ[h^c_{i,r}−h^d_{i,r}], with κ≠0 by (A). This is a genuine second-order map (first order killed by explicit physical combinations), not an independent abstract perturbation. The manuscript's pivot-Schur interpretation follows because first-order projected map from the full central kernel vanishes, making second-order correction independent of any added central-kernel first coefficient.

For fixed source (c,i,r), its p−1 partners s map to p−1 outgoing receivers. Their coefficient matrix entries are (v_r^d−v_s^d)(β_c−β_d)κ. Each determinant is a nonzero polynomial in the common actual outgoing v variables: specialize v_r^d=0 and choose v_s^d=0 except a distinct matching partner in each receiver. All other factors are nonzero. These specializations need not agree as r varies; their nonempty rank opens intersect. Hence each source mark yields independently its p−1 genuine incoming H directions. Over all source-cell incoming edges and p marks these are exactly the second-list basis of (H) modulo the actual exterior spans (Q), proving full global cokernel spanning. Choose central pivot columns and the τ^-2 corrected actual span vectors; all have finite coefficient limits, whose union is an independent N-vector basis. The determinant is nonzero for some actual finite nonzero τ, all moved factor vectors nonzero there generically. No numerical inverse or extrapolation is needed.

## Independent finite replay

Original 5/5 SHA256SUMS pass. Executed the exact original replay.py with inputs.json (read-only; Python+NumPy 2.3.5), exit 0:
- Historical (a,d,b)=(3,3,2),(3,3,3), GF1009: central ranks 168,306; first-order 0; second-order 12,18; actual full ranks 180,324.
- Seven full GF65537 cases, including a=2 and d=a−1: all displayed central ranks, first-order zero, complete second-order ranks and actual evaluated full matrices match. Full ranks 144,96,180,324,420,432,672.
- Six additional larger physical H/transfer checks including a=12,d=15,b=4, with largest checked cokernel 6600, all match. These are explicitly transfer diagnostics, not full dense rank witnesses.

The mathematical proof establishes the unbounded claimed family, not just these diagnostics. No original sources modified by this auditor and no Lean claim.
