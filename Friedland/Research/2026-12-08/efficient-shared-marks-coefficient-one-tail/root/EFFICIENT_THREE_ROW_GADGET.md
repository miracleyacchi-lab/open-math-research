# Five slices, two actual marks, and three independent residual rows

2026-12-08 JST. This is a rational, all-exponent calculation in the actual nu1 starred mixed-head equations. It is not a statement inferred from finite ranks.

## 1. Matrices and conventions

Let D=diag(1,2,3,4,5), and use the two actual mixed first vectors

\[
X=\begin{pmatrix}1&1&1&0&0\\0&0&1&1&1\end{pmatrix}.
\]

Both long factors of both marks are the starred core vector. The marks share their third first-factor slice. After the inherited change of variables v_i=t_i^3 w_i, the homogeneous matrix, with rows grouped by their four types, is

\[
H=\begin{pmatrix}XD^3\\XD^4\\X\\XD^2\end{pmatrix}.
\]

It has rank five. A basis of ker X is given by the columns of

\[
A=\begin{pmatrix}-1&1&1\\1&0&0\\0&-1&-1\\0&1&0\\0&0&1\end{pmatrix}.
\]

Use the following rational left kernel of H:

\[
L=\begin{pmatrix}
4467/136000&-369/8000&-10423/680000&61/8000&-1489/85000&1&0&0\\
-12/17&0&11/85&0&-36/85&0&1&0\\
27/340&-9/20&-63/1700&1/20&-18/425&0&0&1
\end{pmatrix}.
\]

Direct multiplication gives LH=0, and L has rank three. The response to a starred inhomogeneity D^n alpha, with alpha in ker X, is

\[
Q_n\alpha=VD^n\alpha,\qquad
V=L\begin{pmatrix}0\\0\\X\\XD^2\end{pmatrix}
=\begin{pmatrix}
-1489/85000&-1489/85000&83511/85000&1&1\\
49/85&304/85&729/85&0&0\\
-18/425&-18/425&3807/425&16&25
\end{pmatrix}.
\tag{1}
\]

The two zero blocks have two rows each. This response includes the inherited radial elimination. The two mixed core-tail terms vanish here because the tested long covectors annihilate the starred mixed long factors; they are not dropped in a general formula.

## 2. Invertibility for every integer n>=1

Put M_n=VD^n A. Cauchy--Binet, applied to the five diagonal entries, gives

\[
\begin{aligned}
10625\det M_n={}&-7584\,8^n+\frac{100875}{8}\,10^n
+63099\,12^n-131625\,15^n\\
&+55125\,20^n-278640\,24^n
+\frac{5032125}{8}\,30^n-342000\,40^n.
\end{aligned}
\tag{2}
\]

For n=1 and n=2 the determinants are -3092313/21250 and -27857277/2125, respectively. For n>=3 the negative 40^n term dominates the positive 30^n term: 342000*40^3>(5032125/8)*30^3, and the ratio grows with n. The negative 24^n term dominates all three positive terms with bases 20,12,10, since

\[
278640>55125+63099+100875/8.
\]

The remaining terms are negative. Therefore

\[
\boxed{\det M_n<0\quad\text{for every integer }n\ge1.}
\tag{3}
\]

In particular Q_n maps ker X isomorphically onto the three-dimensional homogeneous cokernel for every such exponent.

## 3. Any three distinct first-index/exponent cells

Fix distinct pairs (i_j,n_j), j=1,2,3, where n_j>=1; repetitions of i are allowed, but pairs are distinct. Give each first index an independently variable vector alpha_i in ker X. Then

\[
\det(Q_{n_1}\alpha_{i_1},Q_{n_2}\alpha_{i_2},Q_{n_3}\alpha_{i_3})
\]

is a nonzero polynomial in the alpha_i coordinates.

* If all three first indices differ, (3) lets each column be chosen freely.
* If precisely two first indices agree, their two exponents differ. For their common vector take u=(-1,1,0,0,0). Equation (1) gives Q_n u=-V_1+2^n V_2. The vectors V_1,V_2 are independent, so these two columns are independent at distinct exponents. The remaining, independently variable first vector supplies any third column by (3).
* If all first indices agree, use v=(1,0,-1,1,0). It lies in ker X and

\[
Q_n v=V_1-3^nV_3+4^nV_4,
\qquad\det(V_1,V_3,V_4)=-63099/10625\ne0.
\]

The three response columns are independent by the generalized Vandermonde determinant on the positive nodes 1,3,4 and distinct nonnegative integer exponents. For completeness, this determinant is the ordinary Vandermonde product times a Schur polynomial with nonnegative coefficients and at least one nonzero monomial, after ordering the exponents. It is therefore nonzero on distinct positive nodes.

The same conclusion for one or two cells follows by extending their pair list to three distinct cells; a full-rank three-column witness forces every selected sublist to be independent. This is a simultaneous rank assertion for an entire local plane, stronger than detecting its vectors separately.

## 4. Efficient decomposition of the first slices

For nonnegative integers n,d with n+d divisible by four and 5d<=3n, a nu1 homogeneous configuration with n slices and surplus d is obtained as follows.

If 3d<=n, take d ordinary three-slice/one-mark scalar gadgets and (n-3d)/4 four-slice/one-mark invertible padding gadgets.

If 3d>n, take

\[
b_5=(3d-n)/4,\qquad b_3=(3n-5d)/4
\tag{4}
\]

five-slice/two-mark gadgets and three-slice/one-mark scalar gadgets. Their slice and mark counts are

\[
5b_5+3b_3=n,\quad 2b_5+b_3=(n+d)/4,
\quad3b_5+b_3=d.
\]

All counts are nonnegative integers. Padding has surplus zero. Distinct positive nodes in the scalar and padding gadgets give their established full homogeneous ranks. The total homogeneous matrix has rank n and cokernel dimension d. Moreover, for its block-diagonal mixed first matrix X_0, every column is nonzero and

\[
\operatorname{rank}\begin{pmatrix}X_0\\X_0D^j\end{pmatrix}=2\operatorname{rank}X_0
\quad(j=1,2).
\tag{5}
\]

For a three- or four-slice scalar block this is immediate from two distinct positive nodes. For the five-slice block, a relation on the four rows restricts on its first two coordinates to a linear polynomial in t^j with two distinct roots, and similarly on its last two coordinates; all four coefficients vanish.

The dimension gate 5d<=3n is also necessary for a full d-row pure-first-axis detector in this star-only family: dim ker X=n-(n+d)/4=(3n-d)/4 must be at least d. Thus this construction meets that basic first-axis dimension bound.

## 5. Scaling and a nonzero leading determinant

For a fixed product-chain lower ideal I of size d, assign its long projection the inherited adaptive powers. Write n_c=s+e_j+l and w_c=d*i+e_j+l for c=(i,j,l). All w_c are distinct; all scalar coefficients c(e_j,4+l) are positive. On gadget g multiply its nodes by an independent positive scale R_g, and choose its local first-covector components as R_g^(d*i) times independently variable vectors v_(i,g) in that gadget's first annihilator. Inversely rescale the four row types as in the actual homogeneous equations. Its response to c is then

\[
R_g^{s+w_c}\,c(e_j,4+l)\,Q_{n_c}v_{i,g}.
\tag{6}
\]

Scalar gadgets use their nonzero one-row response in place of Q. Expand the total d-by-d detector determinant into row-block minors. Order the scale variables. Its lexicographically largest exponent vector assigns the largest three remaining weights to a three-row gadget and the largest one to a scalar gadget, successively. This assignment is unique because the weights are distinct. Its coefficient is a product of nonzero local determinant polynomials from section 3 and the scalar lemma. The local vector variables of different gadgets are independent. Hence this coefficient and the full determinant are nonzero.

There is a positive choice of all scales and real local vectors avoiding its zero set and all node-collision hypersurfaces. Full independence of the d named first covectors is another nonempty open condition, since the total first annihilator has dimension at least d. It intersects the determinant open. This argument works for each ideal; to obtain one common marked tuple, transport the chosen named covectors to a fixed abstract reserve basis and then intersect the resulting finitely many nonempty detector opens on the irreducible actual mixed-factor parameter space. The pure-block parameters may depend on the ideal.

This proves full detectors in nu1 under the inherited degree condition s>=d+3. The full-surplus nu3 lift, including its extra E rows and the fixed-reserve compatibility, is proved separately in the accompanying core audit. Arbitrary-dimensional simultaneous stacking and the original-map reconstruction use the pinned Borel and border proofs listed in the manifest.
