# Moving central density: general true lifted exterior quotient with non-diagonal channel

30 December 2026 JST. PAPER partial reduction, no Lean. Complements the exact coupled diagonal pivot and sparse method obstruction, but does NOT assume its same diagonal structure or infer full/nonperfect rank. It identifies an additional actual lift-induced non-diagonal quotient channel.

Use the physical own quotient material as in AOP-2-MovingCentral-CoupledExteriorPivot-OwnQContainment-And-SparseObstruction.md: k selected/virtual labels y_j=b_j, projected x_j=(γ_j,γ_j t_j,0,1) in 3-core, (m−1)(k−1) row-kill radials on m−1 further A rows a_i with B hyperplanes W_i=ann n_i (n_i∈B*, all selected coordinates nonzero), and r'=ρ+m−1 extras with projected A=e4, B labels a basis of W=ann Q. All original last labels independent. In the quotient by common A1, the old own geometry and coordinate residual material unchanged by choosing original A1 lifts. Unlike the previous special diagonal chart, use ARBITRARY row-kill normals n_i, arbitrary actual basis Y_all of W (r'×k rows), arbitrary virtual A1 lifts λ_j and extra A1 lifts μ_u (row-kill lifts zero). Write Nmat with columns n_i (k×(m−1)), Dλ, Dμ diagonal matrices.

Define H_A basis φ_i on row-kill directions with φ_i(a_j)=δ_ij and φ_i(A1 direction)=1, zero on 3/4-core; add φ_m=e4^*, zero on A1. Thus dim H_A=m. Literal Eval on H_A⊗B*:
- row-kill labels force f_i=s_i n_i (i<m);
- virtual k labels then determine f_m=−Dλ Nmat s when these rows vanish;
- extra labels e4+μ_u u0 yield exactly C s, with

    C = Dμ Y_all Nmat − Y_all Dλ Nmat   (r'×(m−1)).

The exact required rank condition for H_A Eval injective is rank C=m−1. This is achievable at the earlier special diagonal witness, thus a nonempty rank-open condition in the current free choices (at fixed Q with enough n restrictions as constructed there). Choose Z a full-row-rank ρ×r' quotient matrix with ker Z=im C, on a nonzero pivot chart; define

    Y0 = Z Y_all,    Y1 = Z Dμ Y_all.

Then Y0 and Y1 row spans lie in W; Y0 has full row rank ρ (Y_all full row rank), and the exact constraint

    Y1 Nmat = Y0 Dλ Nmat

follows from Z C=0.

Let ℓ range over complement A* covectors annihilating the row-kill a_i and e4. For original virtual labels x_j+λ_j u0, ℓ eval is ℓ(x_j)+λ_j ℓ(u0). For extra labels e4+μ_u u0, ℓ eval is μ_u ℓ(u0). Subtract the virtual rows with coefficients of Y_all in each extra row: H_A f_m terms cancel, remaining H_A unknowns s enter via C. Thus quotient by their image gives the EXACT induced normal map on ℓ⊗v:

    M(ℓ) = −Y0 diag_j(ℓ(x_j)) + ℓ(u0) (Y1−Y0 Dλ).

Equivalently M(ℓ)=Y0 diag_j(ℓ(e4−x_j−λ_j u0))+ℓ(u0)Y1. The non-diagonal channel Y1−Y0 Dλ annihilates Nmat but is otherwise not assumed arbitrary. All of these are literal original label evaluation row operations. If M(ℓ) has rank ρ and ℓ∉H_A, then true unowned column probes on Ann(H_A+<ℓ>) leave exactly dim e0=k−ρ, with output parameter v∈ker M(ℓ) and unique H_A-part from pivot solve. Actual output at any shared x∈Ann H_A is ℓ(x)v.

In general **ker M(ℓ) is not the diagonal transform of one fixed K⊃Q**, because Y1 and Y0 may differ and the row weights Dμ mix the basis of W. Thus the previous sparse pair-support dimension obstruction must NOT be applied to this general chart without further reasoning. If Y_all basis is chosen separated by sparse pair supports, prequotient constraints may still preserve pair lines; with mixed Y_all and μ values the two column vectors Y0[:,j],Y1[:,j] can instead be independent, breaking that method obstruction. No claim that this always happens or that enough arbitrary moment maps/coker normal families are realized. The true constraint Y1 Nmat=Y0 Dλ Nmat and both row spaces inside W remain mandatory. 
Potential next task: prove maximal ext+own relative rank using these non-diagonal actual channels while preserving the own special coordinate output image (or activation perturb), not assigning independent Y0,Y1 matrices. Current audited perfect-exterior all-q theorem and special sparse obstructions unchanged. No nonperfect/global closure from this partial formula.
