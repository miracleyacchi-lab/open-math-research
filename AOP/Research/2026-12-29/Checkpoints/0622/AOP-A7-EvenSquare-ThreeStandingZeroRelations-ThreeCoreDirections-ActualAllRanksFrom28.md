# a=7 even square: three standing-zero relations, one exact local cross seed, and all ranks for b>=28

30 December 2026. New exact theorem candidate for independent audit. Extends the previously accepted a7 even-width polynomial upper proof by using ALL THREE available donor cross relation surplus directions in the same true physical donor. There is ONE fixed 56-row local GF1009 witness, not a finite long-width sweep. The lower is already covered by the accepted actual odd-first-axis even-width floor. If accepted, the remaining a7 even squares have b<28.

## 1. Exact local constraint transfer with correlated zero relations

Use prior actual paired-width2 donor at seven marks x_i basis of A=C^7, y_i=(1,lambda_i),z_i=(1,mu_i), i=0..6, tilting into actual receiver B0=C0=C^4. Actual first-order donor relation row i has t=(t_j) for j!=i, sum t=0, alpha_j=t_j/[(lambda_j-lambda_i)(mu_j-mu_i)]. Its true normalized cross coefficients are
  x_i tensor sum_{j!=i} t_j(w_j^B-w_i^B)/(lambda_j-lambda_i),
  x_i tensor sum_{j!=i} t_j(w_j^C-w_i^C)/(mu_j-mu_i).
The cross quotient is A tensor B0 plus A tensor C0, dimension56, after own donor radial graph arms. Six receiver actual marks x,y,z supply four projected vectors x tensor y,Mx tensor y,x tensor z,Lx tensor z. Thus 35 donor relation columns and 24 receiver arm columns, surplus3.

For each row i, its standing B functional lies in V_B=ann(1,lambda) dim5, its C functional in V_C=ann(1,mu) dim5. For c in V_C define R_i c in V_B by off-diagonal entries (R_i c)_j=(mu_j-mu_i)c_j/(lambda_j-lambda_i) for j!=i, and diagonal entry minus their sum. This is an exact linear isomorphism: t_j=(mu_j-mu_i)c_j has sum zero, the inverse recovers c off-diagonal and diagonal. The true B and C functionals associated to t are precisely R_i c and c. 
It would be wrong to impose THREE independent standing constraints on each of B,C: each allowed scalar w space then has dimension4 and already contains constant and its slope vector, so every ordinary relation row would have rank at most2+2=4, insufficient. Instead impose three CORRELATED relations with only rank2 scalar constraints per side.

Fix i=0,1,2. Pick c0,c1 in V_C, set c2=c0+c1. Impose
    (R_2-2R_0)c0 + (R_2-3R_1)c1=0.
Then C standing span is exactly span(c0,c1) if independent and B standing span is span(R0 c0,R1 c1), since R2 c2=2 R0 c0+3 R1 c1. The equation takes values in V_B dim5, hence its coefficient rank at most5 on V_C^2 dim10. Define t_i,j=(mu_j-mu_i)c_i,j offdiag, t_i,i=0. Then all three are genuine sum-zero donor relations, and any actual w^B coordinate in ann(R0 c0,R1 c1), any w^C coordinate in ann(c0,c1) makes all three first-order projected leakages zero. No independent third constraint assumed.

## 2. Literal rational local witness and finite-field certificate

Exact raw:
 AOP-A7-EvenSquare-ThreeSpecialRelations-ExactRaw.json
Replay:
 AOP-A7-EvenSquare-ThreeSpecialRelations-ExactReplay.js
Readback executed output:
 AOP-A7-EvenSquare-ThreeSpecialRelations-ExactReplay.log

The raw integer lambda=[0,1,2,3,4,5,6], mu=[2,17,24,35,101,201,38], coefficients2,3 above, and literal free values [524,580,267,607,530] define an exact RATIONAL witness, as follows. Compute V_C basis by Gauss-Jordan with pivot columns 0,1, free five coordinates. Build 7x10 equation matrix of the displayed relation in these coordinates. Mod1009 rank5 with pivots0..4, exact over Q by dimension bound plus nonzero mod minor. Use the SAME pivot rows and columns selected in the modulo procedure, hence all rational denominators units mod1009, solve for first five variables with the five free literal integer values. This defines actual c0,c1 and c2, NOT a lift treating mod residue t's as literal integers. All off-diagonal t entries nonzero mod p, so true full support. Constraints LB,LC each rank2: upper by exact relation, lower by pivot test. Actual rational w_B and w_C are four columns of their 7x5 kernel bases (first four free-coordinate basis vectors, pivot cols0,1). The same unit-pivot solve fixes rational coefficients. Receiver actual six marks have the literal integer vectors in raw.

The verifier evaluates every physical relation column (for each i, basis t=e_j-e_j0 on its six other labels) and all projected receiver arm columns in the exact 56x59 matrix. Per A row ranks [4,4,4,5,5,5,5], sum32, so prescribed three zero relations are exactly the local leakage kernel; the combined rank is56 with selected column indices
 [0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]
 and determinant residue640 mod1009. Thus actual characteristic-zero cross-full witness on the specified fixed rational slope and relation data. It also evaluates the three bilinear forms below on the four legal B/C witness kernel basis slots, each rank3, certifying nonzero in the common actual constrained scalar parameter spaces.

## 3. Three true pure core directions on one donor simultaneously

In prior exact relation calculation, when global projected first-order leakage vanishes at row i, first-order cross tensors are W tensor z_i+y_i tensor Z. More explicitly, from U=sum alpha_j(mu_j-mu_i)e1 and V=sum alpha_j y_j, one gets W=sum alpha_j w_j^B and Z=sum alpha_j(w_j^C-w_i^C) by the standing B,C annihilations. Subtract eta times the actual B,C arms at i in W,Z, divide by eta². Exact pure receiver tensor for this relation:
  x_i tensor [sum_{j!=i} alpha_j(w_j^B-w_i^B) tensor (w_j^C-w_i^C)].
This identity follows by expanding previous pure response and holds for all three t_i independently at same eta; no cross coefficient omitted, no formal second-order vectors unrelated to tangent span.

Choose simultaneously ONE receiver pure pair u in B0,v in C0 and scalar label arrays B=(b_j) in common B constraint kernel, C=(c_j) in common C constraint kernel; put w_j^B=b_j u,w_j^C=c_j v. True outputs for three relations are Q_i(B,C) x_i tensor u tensor v, where Q_i=sum alpha_j (b_j-b_i)(c_j-c_i). The literal certificate gives each Q_i nonzero on the common constrained arrays (rank3 restriction, sufficient), hence their product nonzero polynomial on irreducible product of two kernels. Choose B,C meeting all three nonzero conditions. This provides the simultaneous three-dimensional actual pure output span span(x_0,x_1,x_2) tensor u tensor v for ANY chosen u,v and any three independent A directions x_0,x_1,x_2 extendible to A basis. A single BC pair used by the three directions is genuine; we do not claim three independently arbitrary BC pairs per donor.

Fix rational slopes and t_i as in witness throughout. Actual donor parameter space GL(A) times linear spaces for each of 4 B and 4 C coordinate array constraints is irreducible. Cross-full open from §2 holds on this space with unrestricted six actual receiver marks. Diagonal full for all distinct slopes and A basis as prior. For interdonor cross-full with fixed slopes, nonempty commutator determinant remains true: put first graph matrix L=diag(lambda); conjugate other M=diag(mu) by I+epsilon T. Leading commutator epsilon[L,[T,M]] has arbitrary offdiag entries via nonzero differences of distinct eigenvalues; take T weighted cyclic permutation offdiag so leading matrix invertible. Hence generic invertible commutator even with these fixed spectra, for each ordered distinct donor pair. All such nonempty rank opens pull back to full common product and meet.

## 4. Actual core packing in 12 donors

Use six receiver marks with distinct A-coordinate basis factors e_1,...,e_6, generic y,z in C^4. In each used A row, actual receiver core tangent span has own matrix tangent dim7 plus five generic foreign radial vectors independent modulo it (quotient dim9). Thus local core span dim12, local quotient dim4. In unused A row, six generic radial products independent, quotient dim10. These rank opens all meet on actual receiver y,z tuple, as in prior receiver independence proof; no requirement coordinate supports for long factors. Hence total core quotient dim6*4+10=34.

Allocate one of three possible pure outputs per row per donor, never repeat an A row at same donor. Across 12 donors choose unused A row on 10 donors. Residual 2 slots in each of those10 donors and3 in each of remaining2 gives26 slots. Need four placements for each of the6 used rows, total24. Complete unit donor-row edges, apply exact Hall: for subset X of used rows size<=2 every donor has at least |X| residual slots, hence available 12|X|>=4|X|; size>=3 total26>=4|X|. Thus integral assignment; any leftover slots fill arbitrary different A rows at each donor to have 3 independent directions. For chosen donor map its three special basis rows to these assigned A basis directions. By §3 choose one pure pair per donor variable, actual outputs include all assigned A row products. For any fixed row its 4 or10 assigned distinct donors yield independent projected pure BC vectors on nonempty rank open (pure tensors span quotient). All per-row opens intersect in common independent donor BC pair space. This witnesses full actual receiver core quotient from 12 donors plus unchanged actual receiver core tangent span.

For any N>=12 extra donors unconstrained for this packing. The full-core rank open remains nonempty in actual joint donor/receiver parameter space; intersect with each donor cross-full open and all donor-donor/diagonal opens from §3. Different witnesses for these opens permitted because common space irreducible, no need same restricted A bases or pure BC scalar specialization. Thus all rank conditions meet simultaneously. At finite small nonzero tilt, original actual tangent columns, normalized first-order cross limits, exact second-order pure core responses and unchanged receiver tangents prove full ambient true tangent rank. Every vector was from actual tangent span; no abstract rank inference.

## 5. Exact even square classification threshold

b=c=2m, m>=14, receiver width4 (m0=2), N=m-2>=12. Number marks 6+7N=7m-8. Exact expected ratio 7m-D_b, D_b=35b/[2(2b+5)] lies strictly between8 and35/4 when b>=28, since 3b>80. Thus literal r_c=7m-8 and r_f=7m-9. Above proof gives true ceiling full ambient. Prior root-PASS checkpoint0164 c104c7ff07ab0dd2c25073c4af795ff700a03056 AOP-2-General-Odd-Square-Even-Width-Floor-Minimal-Receiver-Cokernel.md gives genuine independent floor at 7m-9 on this exact plateau (same width4 receiver, five actual independent marks), all N. Hence all ranks follow by monotonic tangent span and direct subcollection for a=7 even b=c>=28.

Remaining even square widths are 8,10,...,26, not solved by this theorem. Odd a7 square prior sharpened theorem gives b>=85 and is separate. No all finite square or strict off-square conclusion. The only numeric work is one fixed local actual cross/response certificate, exact rational lift and nonzero mod-p minor; no full ambient rank sweep.
