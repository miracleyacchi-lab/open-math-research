# Last-axis exact rank and near-unbalanced boundary (mathematical proof, not formalized)

Let K=C, k≥3, d_i≥2, W=⊗_{i<k}K^{d_i}, M=dim W, L=∑_{i<k}(d_i−1), C=K^c, c=d_k (largest dimension), m=M−L. Let X be the Segre product and Y the product of the first k−1 factors. For nonzero pure p∈W, write T_p for the affine cone tangent (sum varying one factor). Its dimension is L+1: at a basis tensor the independent coordinate directions are the tensor itself and the ∑(d_i−1) coordinates that vary exactly one index, and GL transports this to any nonzero pure p. Pure tensors span W. Write h(r) for maximum Jacobian rank (= affine secant cone dimension in characteristic zero), h(0)=0.

## Theorem A (exact formula)
For 1≤r≤min(c,M),
h(r)=r c + r min(L,M−r)
    = min(r(c+L), r(M+c−r)).
Proof: pick r pure p_i and linearly independent C marks e_i (extend to a basis). S=span(p_i). The cone tangent sum at p_i⊗e_i is the direct sum, over c slices, of S+T_{p_j} for j≤r and S for j>r. There is a common nonempty Zariski open set with dim S=r and dim(S+T_{p_j})=min(M,r+L) for every j. For each fixed j, choose p_j and complete using r−1 pure tensors whose cosets span an independent list in W/T_{p_j} up to its dimension M−L−1, possible because pure tensors span the quotient. Each required rank lower bound is a nonzero minor on the irreducible pure-factor parameter space; product of these finitely many nonzero polynomials is nonzero. Likewise S dimension r is achievable by r coordinate tensors. Thus all rank lower bounds hold at the same tuple, yielding r min(M,r+L)+(c−r)r. For all configurations the dimension is at most r(c+L) by sum of tangent dimensions. Every rank-r tensor has last flattening matrix rank ≤r; the determinantal variety of M×c matrices rank≤r has affine dimension r(M+c−r) (rank-r chart with invertible r×r corner, other block determined by Schur complement; closure adds lower ranks). This proves equality. For every r≥M, all tensors are a sum of M products by expanding in a pure coordinate basis of W, so h(r)=Mc.

## Theorem B (general upper terminal)
If max(c,m)≤r≤M, h(r)=Mc. Indeed use r generic pure points with S dimension r and S+T_{p_i}=W for all i, following the same finite-open proof. Choose nonzero marks z_i spanning C. The tangent sum contains S⊗C, and its projection to (W/S)⊗C contains ((T_{p_i}+S)/S)⊗z_i=(W/S)⊗z_i for every i. These span the quotient, so the tangent sum is full. For r≥M use coordinate expansion. This directly handles the near-unbalanced band: for c=m−t≥1 with t≥0,
Mc/(c+L)=m−Lt/(M−t).
If t(L+1)<M then Lt/(M−t)<1, so ceil(Mc/(c+L))=m and the upper critical rank is solved (not generally the floor).

## Exact classification in the boundary region
If c≥m−1, all r are settled: for c≤M−1 and r≤c, A applies; if r≥max(c,m), B applies. For c=m−1, c+1=m and the two critical ranks are c and c+1 (c>0, L>0); A yields full column rank at c, B fills at c+1. For c≥m, r≥min(c,M) fills. The only defective ranks in the c≥m region are m<r<min(c,M): the flattening dimension is then strictly less than both r(c+L) and Mc. Actual affine defect is min(Mc,r(c+L))−r(M+c−r), not the unclipped expression. The cases c≤m−2 still have exact nondefectivity for all r≤c. In particular, for k=3 with d_1=2, m=d_2≤c, every rank is classified. For k=3 critical boundary c=(a−1)(b−1)=m−1 is handled without any unresolved H3 premise.

For c> M, full at r≥M; application of A on r≤min(c,M) covers all remaining r. For k=2, use ordinary determinantal rank formula independently.

## Provenance / acceptance
Reconstructed elementary proof of substantially known results, not a claim of priority or global AOP closure. See CGG arXiv:math/0609054 Thm2.4, Rem2.5, Cor2.6; AOP math/0607191 Lemma4.1, Prop4.3, Thm4.4. Proof independently checked for the dimension formula, open condition, upper bound, and c=m−1 integer boundary. Expected projective dimension equals affine rank−1. No Lean compile yet. Dependencies for later Lean: pure basis/span; affine tangent rank; polynomial nonzero simultaneous specialized witness; flattening determinantal rank bound and Jacobian/image dimension comparison. No numerical search or assumptions about H3.
