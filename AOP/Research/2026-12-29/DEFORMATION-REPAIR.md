# First-order mixed-sign repair criterion (exact conditional-to-witness lemma)

Work over infinite field K (e.g. C). Given a matrix A(t)=A0+t A1+… over K[t] of rank r at t=0, define linear map
delta: ker(A0) → coker(A0), u ↦ A1 u mod image(A0).
If rank(delta)=e then generic rank A(t)≥r+e.

Proof: choose constant changes of bases making A0=diag(I_r,0) in rectangular block form. In K[[t]], the leading r×r block P(t) is invertible, and the Schur complement of P equals t times the lower-right block of A1 + O(t²); the offdiagonal blocks vanish at t=0 and their product contributes order≥2. The lower-right coefficient represents delta. Pick a nonzero e×e minor of that coefficient. The (r+e)-minor using the r leading rows/columns and those e complementary rows/columns has first nonzero coefficient at degree e equal to that minor times det P(0)≠0. Its determinant is a nonzero polynomial, so a scalar specialization over any infinite field avoids its finitely many roots. This is an exact rank lower bound, not an equality claim; no proof of existence of a high-rank delta for all formats is assumed.

## Physical AOP specialization
Split last factor C=C0⊕C1. Choose true pure W owners p_i and actual last marks z_i supported in one summand. For each T_i of W choose a complement H_i of the line Kp_i in T_i. A reduced tangent parameter domain is ⊕_i(H_i⊕C); map at z_i is F_z((a_i,b_i))=Σ_i(a_i⊗z_i+p_i⊗b_i). For z_i nonzero this has exactly the image of the ordinary full tangent span, with internal radial duplication removed. Move each mark by t w_i, with w_i in the opposite summand. p_i and H_i stay fixed. F(t)=F0+tF1 with F1((a_i,b_i))=Σ_i a_i⊗w_i. Conditional repair criterion:
if the induced physical kernel-to-cokernel map
ker F0 → (W⊗C)/image F0,
(a_i,b_i) ↦ Σ_i a_i⊗w_i mod image F0
has rank≥ min(N,rD)−rank F0 then expected parent rank is attained. For a rank deficit one, it suffices that the displayed sum is nonzero in the actual quotient for one actual kernel vector and one allowed motion. The same point, K, actual owners and matrix are retained. Children do not need to be same-sign if this deficit is repaired. At fixed t the z_i must remain nonzero; choose t avoiding the finite bad set.

This is a precise sufficient bridge towards mixed-sign AOP induction and V24 collision/owner geometry. The actual rank of the induced map, and uniform supply of motions, are open. It is not valid to assume generic maps independent in the quotient absent a witness. Later Lean route: block Gaussian elimination/adjugate and polynomial valuation or coefficients; kernel/cokernel rank certificate; nonzero minor specialization. No Lean proof or full AOP claim.
