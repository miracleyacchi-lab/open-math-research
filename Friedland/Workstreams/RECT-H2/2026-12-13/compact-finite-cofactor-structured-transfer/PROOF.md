# Compact finite cofactor realization for the one-sided structured three-product lemma

RECT-H2 only, 2026-12-13 JST. Faithful simplification of the relation-space realization in canonical paper §2.1 (2c864453cf1c21eb6a62743121b5834ac26ce89e, PROOF.md blob 4bbee2c4a964851f27cf6274c9483f07b2e75883), based on its same witness s^2 e_j + e_(j+1). This supplies the **structured transfer** part of that section; it does not replace the remaining free-rank theorem of §2(a,b), the combined elimination of §3, or the exact H2 endpoint. Mathematical proof below, not a verified Lean theorem.

## The finite transfer theorem

Let N,n,F,H be natural dimensions with N>0 and 2N<n<=3N. Set d=3N-n, so 0<=d<N. Fix any three complex matrices P_0,P_1,P_2 of shape F x H. Suppose some free matrices W_k of shape n x N give rank at least r for

    X (H x N) |-> sum_(k=0)^2 P_k X W_k^T.

Then there are distinct nonzero scalars s_1,...,s_n and a matrix U (n x N) such that the SAME bound holds with W_k = diag(s)^k U. In fact the s_i may be fixed beforehand, distinct and nonzero, independent of the P_k and r. The concatenated matrix [U,diag(s) U,diag(s)^2 U] can be chosen of full row rank n; U can also be chosen of rank N.

In particular the entire intermediate range 2N<n<=5N/2 of the original §2.1 is covered once its free three-product rank bound is established. The remaining range n<=2N continues to use the original Fourier construction or the original aligned elementary cases.

## 1. One explicit witness at fixed nodes

Use zero-based coordinates e_0,...,e_(N-1) and polynomial columns

    h_j(s) = s^2 e_j + e_(j+1),   0<=j<d.

Write H0 for the 3N x d coefficient matrix of these polynomials, ordered by degrees 0,1,2. Its columns are independent (the degree-zero block already has rank d). Let J be the d x N selector of rows 1,...,d. Then J H0(s) is upper triangular with diagonal 1, and hence has determinant 1 for every s. This includes d=0, using the empty matrix determinant 1.

For an arbitrary scalar s, the following row vectors annihilate H0(s):

    rho(s) = (1, -s^2, ..., (-s^2)^d, 0, ..., 0),
    e_j^T,  d+1<=j<N.

Partition the fixed distinct nodes into one group of 2d+3 nodes and N-d-1 groups of three nodes, one for each j>d. The total is n=2d+3+3(N-d-1). Use rho(s_i) as row i of U0 in the first group, and e_j^T in each corresponding three-node group. Put L=diag(s_i), W0=[U0,L U0,L^2 U0]. Then W0 H0=0.

The matrix W0 has full row rank, by an explicit square submatrix. In the first group select degree/coordinate pairs (0,j),(1,j) for 0<=j<=d, and (2,d). Their exponents are 0,1,...,2d+2, and the columns are signed powers of s_i. The resulting (2d+3)-square block is a Vandermonde matrix with nonzero column signs. For each other group choose (0,j),(1,j),(2,j), giving a three-square Vandermonde block. All off-group entries of this selected submatrix vanish. Its determinant is nonzero. Thus rank W0=n. Also U0 has rank N: the first group has rank d+1 by the ordinary Vandermonde determinant on s_i^2 if the first-group squares are distinct. Alternatively, without any restriction on squares, 2d+3 distinct s_i give at least d+2 distinct squares, and selecting d+1 suffices. Each remaining group contributes its own disjoint coordinate. This proves rank U0=N for any fixed distinct complex nodes, not just positive real nodes.

## 2. Polynomial family of structured annihilators

Let K=(K_0;K_1;K_2) be an arbitrary 3N x d coefficient matrix and K(s)=K_0+s K_1+s^2 K_2. For each fixed s_i, write r_i^0 for the explicit row of U0, J for the above fixed selector, and B_i=J K(s_i). Define the row

    u_i(K) = det(B_i) r_i^0 - (r_i^0 K(s_i)) adj(B_i) J.

Every entry is polynomial in K. There is no inverse, variable choice of a pivot, or rational-function pole. The adjugate identity proves literally

    u_i(K) K(s_i)
      = det(B_i) r_i^0 K(s_i)
        - (r_i^0 K(s_i)) adj(B_i) B_i
      = 0.

This holds even at degenerate B_i. At K=H0, the second term vanishes and det(B_i)=1, so u_i(H0)=r_i^0. Form U(K) from the rows u_i(K) and W(K)=[U(K),L U(K),L^2 U(K)]. We have W(K) K=0 identically. At H0 the ranks of K, U(K), and W(K) are respectively d,N,n. Consequently there is a nonzero product of three rank minors, or the existing GenericRankOpen.rank_bound_polynomial certificates, ensuring all three ranks simultaneously. On this nonempty polynomial open, rank-nullity gives

    ker W(K) = im K

because im K is contained in ker W(K) and both have dimension d.

This is the original generic relation-space realization with a finite polynomial certificate. It requires neither a resultant nor a Grassmannian, nor a proof about poles of rational functions.

## 3. Transfer the free rank by a single augmented matrix

Use X of shape N x H (transpose of the source variables in the theorem). Write

    I_P(X) = stack_(k=0)^2 (X P_k^T),     (3N x F).

For a concatenated W, the transposed output is W I_P(X). The fixed P_k are kept throughout.

First choose a free W of full row rank n for which rank(X |-> W I_P(X)) >= r. This is possible by the common nonzero polynomial rank-open argument: the assumed free witness supplies the rank bound at this fixed P; arbitrary n x 3N matrices have a full-row-rank witness independently. The product of the two certificates is nonzero. Let K* be any matrix whose columns are a basis of ker W, so rank K*=d.

For an arbitrary coefficient matrix K, define the augmented linear map

    C_K : (X,Y) |-> I_P(X) + K Y,
    Y of shape d x F.

Its coefficient matrix is polynomial (indeed affine-linear) in K. Whenever W has full row rank and im K=ker W, left multiplication by W on the image of C_K has image equal to the image of X |-> W I_P(X), and its kernel is precisely all matrices whose columns are in im K. The latter subspace is the image of Y |-> KY, of dimension d F. Indeed it is included in im C_K by taking X=0, and contains every matrix annihilated by W. Thus ordinary rank-nullity on im C_K gives the exact identity

    rank C_K = rank(X |-> W I_P(X)) + d F.

At the free witness K*, rank C_(K*) >= r+dF. Apply the polynomial rank-open lemma to C_K at this witness and intersect it with the three nonzero rank conditions of §2. Choose one K in this intersection. Then the **actual structured** W(K) has ker W(K)=im K and rank U(K)=N. The same exact rank identity now gives rank(X |-> W(K) I_P(X)) >= r. Transposing the output yields the claimed structured map with W_k=L^k U(K). No independent realization of the right moments is assumed.

## 4. Minimal Lean translation, avoiding new proof chains

Use the existing pinned Mathlib plus GenericRankOpen. The only substantive new witness is §1, with its explicit selected-column Vandermonde blocks. Build the polynomial family as one matrix expression, prove W(K)*K=0 by Matrix.adjugate_mul, and invoke simultaneous_rank_bounds for the four rank conditions (K,U,W,C). The augmented rank identity in §3 is rank-nullity on an image, equivalently a sum of a range with a kernel; use the existing CastlingIdentity argument rather than reimplementing tensor-bundle geometry.

Pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 signatures checked:
- Mathlib/LinearAlgebra/Vandermonde.lean: Matrix.det_vandermonde_ne_zero_iff; Matrix.eq_zero_of_forall_index_sum_pow_eq_zero.
- Mathlib/LinearAlgebra/Matrix/Adjugate.lean: Matrix.adjugate_mul (A) : A.adjugate * A = A.det • 1.
- Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean: LinearMap.finrank_range_add_finrank_ker, finrank_sup_add_finrank_inf_eq.
- Existing GenericRankOpen.rank_bound_polynomial and simultaneous_rank_bounds; existing CastlingIdentity.fixed_rank_identity.

No new active Lean module is introduced while the measured focused verification of SharedColumnOpen and GroupedPathKernel is running. Preserve the canonical paper and current exact endpoint. This proof replaces only the algebraic-geometric explanation of generic relation-space realization; it does not discharge the independent free Fourier/castling rank bound, full combined elimination, generic prescribed-data left rank-open, remaining outside-strip gate, or final official statement.

## Verification state

Latest focused failure 49083998371 / 150985129288: parser placement of omit in SharedColumnOpen; finite-sum arithmetic and linter errors in GroupedPathKernel. Concurrent RECT-H2 commit dc6d9060f2f856fa49addd4daf426077d6a4001c already repaired these exact issues before our proposed update. Its focused CI 49084345711 is running; do not duplicate or overwrite that correction. Previously PathDimensions passed strict build/kernel/11 axiom audits at unchanged blob d36d9a1c69b9f6b362667c33cae19ea5d997f7d0. The present finite cofactor transfer is a mathematical proof simplification, not new Lean verification or official submission.