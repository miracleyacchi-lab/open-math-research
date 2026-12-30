# Own residual 3-core packet: one actual probe sharply full rank via Loewner pole rows

30 December 2026 JST. PAPER partial theorem, no Lean. Consumes only the exact 3-core packet reduction of AOP-2-OwnResidual-ThreeCoreOffDiagonalPolynomialChain-ExactEqualGap-And-MixedBoundaryTarget.md §1. No parity/equal-gap restriction. For h selected own last columns with common earlier t killed A directions, total p=mk+ρ orders, a−t=m+2, r'=ρ+m−1≤k−1, residual e=k−1−r' (0≤e≤k−2), all actual nonzero pure projected labels as in that reduction, we prove ONE additional genuine AC radial probe has exact maximal rank min(k,h e) whenever h≤e+1 (or e=0). In particular if h e≤k then one probe fully closes that isolated packet; if h e≥k it contributes k independent rows. This does not itself pack arbitrary global own packets into a jointly efficient critical count or handle unequal prior advancement.

## 1. Physical equations and freedom

As in the exact packet reduction, use k−h outside original radial labels as virtual x_j⊗b_j for j>h; kill m−1 A rows by (k−1) generic B radials per row (annihilating own y_i removes last direction), and use remaining r' outside actual radials on e3⊗W. In the 3-core choose x_i=(γ_i,γ_i t_i,1), all γ_i=1/g_i nonzero, t_i distinct. Own y_i=b_i on selected h columns, virtual labels b_j otherwise. Remaining unknowns B_ij=T_i(e3,b_j), with B_ii=0, rows in Q=W^⊥ of dim e+1. The normalized 1D cell normal has nonzero eval on e3 (γ_iγ_j(t_j−t_i)). A genuine probe A=e2, C coefficient 1 on all h selected last columns, zero others, gives exactly k scalar equations

    Σ_{i≠j} (g_i−g_j)/(t_j−t_i) B_ij =0   (j=1,...,k).

Choose Q through any basis matrix of size k×(e+1), rows a_j∈(C^(e+1))*. Then B_ij=a_j(v_i) with v_i∈ker a_i, each dim e if a_i nonzero, and Q rank e+1. These a_j are true free choices of Q (annihilator W defines the r' actual e3 outside radial B vectors). In particular no generic residual shape independent of original radial labels is assumed; every desired Q witness is a genuine coordinate-packet witness.

## 2. Selected owner rows

If e=0 there is nothing to prove. Let h≥2 and h≤e+1. Choose selected a_i coordinate functionals e_i^* in C^(e+1) for i≤h, and distinct t_i and distinct nonzero g_i. Selected output equation j≤h acts on block i≠j by nonzero scalar times a_j|ker a_i, and has no term on block j. These h output row functionals are independent: for each j choose any i≠j and inspect coordinate j of v_i; only selected row j uses it among all selected rows, with nonzero coefficient. Thus the selected row rank is h. For h=1 its sole selected row is zero, treated separately.

## 3. Independent physical outside row construction

Fix these selected owner data. For a new virtual row j>h, the data (t_j,g_j,a_j) are freely selectable actual factors independently of other virtual rows. Its output row on the fixed domain ⊕_{i≤h} ker a_i is

    r(t,g,a)=(((g_i−g)/(t−t_i)) a|ker a_i)_{i≤h}.

The family of these row vectors spans the entire h e-dimensional dual. For any chosen i, choose g≠g_i, take t→t_i while avoiding all existing nodes, and multiply by (t−t_i)/(g_i−g). The limit has only block i nonzero, there equal a|ker a_i. Varying a gives every functional on that block. The linear span of the actual finite parameter rows is a finite-dimensional closed linear subspace and contains all these limits. Thus it contains every block dual and hence the whole domain dual. The same argument permits excluding finitely many forbidden t or g values as needed, including zero g.

Choose the k−h outside row parameters in succession, each contributing a new independent functional whenever current rank is below h e. For h≥2, start with h independent selected rows, giving maximal rank min(k,h e). For h=1, start zero; k−1 outside rows suffice for e≤k−2, giving rank e. This proves existence of a nonzero maximal rank minor in the chosen virtual row parameters. Q full column rank and all a_j nonzero/radial nondegeneracy are ALSO nonempty open conditions: selected a_i chosen independent, can complete them among k−h arbitrary outside rows since e+1≤k; t_j distinct and g_j nonzero are ordinary opens. They meet the maximal rank open in the SAME free outside parameter product. Thus actual Q, W, virtual owner labels and probe are all physical and correctly dimensioned.

Lift the packet quotient factors to original A, keep candidate rank in the actual projected chart, and intersect with any other supported packet and prior-cycle rank opens where the common killed-direction assumption holds. The proof is a literal nonzero minor, so generic rank follows. It is valid for arbitrary parity and no need for polynomial equal gaps.

## 4. Immediate exact all-q packet corollaries and limits

If h e≤k and h≤e+1, the one probe is already column-full on h e packet variables, so rank min(h e,qk) for all q≥0 (q=0 trivial). For e>0, write h0=floor(k/e), h1=ceil(k/e). If h0,h1≤e+1, then isolated packets of size h0 and h1 have all-q expected rank: h0 as above, h1 has one independent full-k probe if h1 e>k, and two probes fully close by splitting into disjoint supported subpackets of sizes h1−1≤h0 and 1, each killed by one probe. Their original factors can be chosen at the intersection of the two nonempty supported-packet rank opens; their actual conormal variables are direct by last column. q>2 adds arbitrary probes. This applies to large central e proportional k.

The remaining global own completion still has a real integer problem: when k/e not integer, mixing h0 and h1 packets creates opposite signed room; cannot just add separate maxima and count the resulting deficiencies as proof. Need true cross-packet correction or packet theorem at larger arbitrary h/q. Also prior full-cycle schedule may leave some own columns with t−1 advances instead of t; those have a 4-core/higher residual and are not included here. The improvement is the exact one-probe rank and stated small packet all-q, nothing more.
