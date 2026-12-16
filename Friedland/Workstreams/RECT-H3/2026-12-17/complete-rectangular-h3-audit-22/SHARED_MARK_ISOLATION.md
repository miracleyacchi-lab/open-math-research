# RECT-H3 audit 22: shared-mark isolation in a self test

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Dependencies: 406860f29b06ae98dba887dbedf753496ea0803d, complete-rectangular-h3/LOWER34.md and lower34.mjs. Previous snapshot 8c4df02854961c98d8dc26d5e49cfbb7603d25a7; comparison to main was identical.

## General theorem
Let p>=k>=1, p,n>=2, N=pn-H-1>=1. Let K in X⊗Y be the span of e_1⊗f_1 and N generic products x_h⊗y_h, where X=C^p, Y=C^n. Use exactly the same owners in both sides of LOWER34's self test. Write D=(k-1)n-H. If H<=2(p+n-3) and either D<=0, or D=1 and N>=max(p,n), then the self system is injective generically.

Proof: lift each coefficient b_h to K^perp annihilating x_h⊗Y and X⊗y_h. Let T=e_1⊗Y+X⊗f_1. Let E be the external cells i>k,u>1, and P the private cells (1,u) for u>1 and (i,1) for i>k. For each t in T the vector (b_h(t)) lies in the left kernel of the N by |E∪P| matrix A=(x_hi y_hu). Its column count is (p-k+1)n-1=N-D. Any fixed coordinate projection of rank-one products spans the coordinate space (specialize to the coordinate products); hence the generic rank of A is min(N,N-D). For D=1 all N-1 row minors are simultaneously nonzero on a nonempty open, by the same coordinate specialization for each minor. Its left kernel is then spanned by w with every entry nonzero.

If D<=0 all b_h annihilate T. If D=1, their restrictions to T are w_h λ for a single λ in T*. The owner tangent forces λ(e_1⊗y_h)=λ(x_h⊗f_1)=0 for every h. Since the x_h span X and y_h span Y generically when N>=max(p,n), λ=0. Thus all b_h annihilate T in either case.

For each h, quotient X by span(e_1,x_h), Y by span(f_1,y_h). The quotient dimension is (p-2)(n-2). Both the mark and owner vanish; the other N-1 generic products span min(N-1,(p-2)(n-2)) dimensions since the projected rank-one products span the quotient. Therefore the remaining annihilator dimension is max(0,H-2(p+n-3))=0. All b_h vanish. All generic rank conditions are nonempty opens on the same irreducible parameter space, so their finite intersection is nonempty. QED.

This is sufficient, not necessary, and does not use the previous pooling formulas as mathematical premises.

## Catalog audit
The literal fixed catalog reconstructed 2343 ordered tuples; applying the inherited audit20 conditions gave 743 residual cases, 182 self, all with one mark. The new D<=0 criterion covers 150; D=1 covers 4. Conditional on the previously claimed 1600 general replacements, the new total is 1754, leaving 589 (561 distinct-group, 28 self). The 28 self cases were all independently certified modulo 1009 using actual shared owners and complete external/private equations after owner tangent elimination. See explicit28.py. Sum of checked columns 848, all first attempt with seed 220028. Full rank of the reduced system together with verified product and owner chart ranks implies injectivity of the full polynomial system in ambient covector variables over F_1009; its nonzero integer minor lifts to C. No assumption of kernel dimension constancy after lifting.

The optional all-182 numerical replay hit a local timeout at 125 successes (93 isolation, 4 one-dimensional, 28 explicit), sum 19543 columns, all first attempt. Remaining 57 are covered by the general theorem, not numerically replayed. The standalone 28 replay was successful.

Classification reproduction: use the audit20 classify.mjs to reconstruct residual tuples, then for each residual same=1 and z>0 assert s=1 and compute D=(k-1)*n-H, N=p*n-H-1. Classify as isolation if H<=2*(p+n-3) and D<=0; one-dimensional if same H bound and D==1 and N>=max(p,n); otherwise explicit. The previous general proofs are not re-audited here.

Full H3 and the global geometric dependency audit remain incomplete. No H2, Lean, or official submission changes.