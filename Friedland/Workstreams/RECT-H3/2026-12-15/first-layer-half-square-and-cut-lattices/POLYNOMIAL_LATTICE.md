# Polynomial-lattice test for a positive contact cut increment

**M.** Use the actual contact cut argument, at its first positive increment \(v\) or any later one. Write \(N=ab,\ L=a+b-2,\ r,\ E,\ w=L-m-j,\ t=w-v\) in the original notation. The following estimate is particularly useful at large aspect, since the leading term of the lower bound on \(v\) involves both axes, not only the smaller one.

Set \(K=\min\{l:l(a+b-l)>r\}\). For a positive increment put \(R=r-v,\ k_*=K\). If \(v=1\) or
\[
                   (2K-1)(r-v)>2N-4 ,
\]
one may take \(R=r,\ k_*=\max(K,k)\), where \(k\) is the matrix rank of a generic original \(F_i\). In either case a necessary condition is
\[
 \begin{split}
 v&\ge(R+k_*)(1/a+1/b)-2-\frac{R-3}{a k_*},\\
 m+j+t&\le(N-R-k_*)(1/a+1/b)+\frac{R-3}{a k_*}.              \tag{10}
 \end{split}
\]
The two lines are equivalent. All rank and generality assertions here are over the complex numbers. No numerical tests are presumed.

## A common matrix polynomial at the marked nodes

Use the rational-curve construction for a positive increment: on the \(r-v\) unselected marks there are distinct nodes and a nonzero homogeneous matrix polynomial \(G\) of degree \(v\), every coefficient of which belongs to \(W\), having nonzero values in \(P_i\) at their corresponding nodes. In particular the generic polynomial rank is at least \(K\). In the construction the coefficient words for the \(v\) selected marks are nonconstant fractional linear functions of the common parameter. Their poles, including infinity, are pairwise distinct or all equal at the generic point. Indeed coincidence of two poles is equivalent to an affine relation between the two words, and the selected-label permutations on the irreducible generic bundle of choices of \(x\) carry any selected pair to any other. If all are equal and \(v>1\), all unselected singular values are represented up to scalars by a single matrix pencil. This contradicts the rational-curve incidence count at degree one under the stated strict test, using \(r-v\) unselected marks. If all poles are distinct, clearing the \(v\) denominators in homogeneous coordinates gives at each such pole a nonzero multiple of the corresponding \(F_j\). These poles are different from every unselected node. This proves the stronger choice of \(R,k_*\), since the generic rank is at least the rank at any one pole. For this argument the unselected values alone would suffice without the stronger choices.

Make a common fractional linear change so that the \(R\) nodes \(\lambda_i\) used are finite, and dehomogenize. We have
\[
 x_i^t G(\lambda_i)=0,\qquad G(\lambda_i)y_i=0,\qquad
 x_i^t G(z)y_i\equiv0 .
\]
The last identity, in particular \(x_i^t G'(\lambda_i)y_i=0\), is essential.

## Lattices and their cost

For a list of nonzero projective vectors \(x_i\in\mathbb P^{a-1}\) define
\[
 \mathcal X=\{f\in\mathbb C[z]^a:x_i^t f(\lambda_i)=0\text{ for all }i\}.
\]
This has a polynomial basis given by the columns of a matrix \(A(z)\), with determinant a nonzero constant times \(\prod_i(z-\lambda_i)\). Indeed start with the identity. At each new node the old basis is invertible, so after a constant basis change the one restriction says precisely that the first polynomial coefficient is divisible by \(z-\lambda_i\). Multiplying that column by \(z-\lambda_i\) updates the basis. By elementary polynomial column operations arrange independent column leading vectors: if there is a dependence, cancel the leading term of a column of highest degree participating in it by polynomial multiples of the others. This lowers the total degree and preserves the basis. Thus the sorted column degrees \(d_1\le\cdots\le d_a\) are nonnegative and sum to \(R\). Similarly form \(B(z)\) for the \(y_i\), with column degrees \(e_1\le\cdots\le e_b\), sum \(R\).

For generic pairs and **arbitrary** distinct common nodes the following bound holds:
\[
 \mathsf C(d)+\mathsf C(e)\le R-3,\qquad
 \mathsf C(d)=\sum_{i<j}\max(0,d_j-d_i-1).                     \tag{11}
\]
Here is a parameter proof. With nodes fixed, matrices \(A\) having the specified degrees and invertible leading matrix start with \(aR+a^2\) parameters. The \(R\) determinant vanishing equations at the nodes have independent differentials there. To vary just the determinant at \(\lambda_i\), take a right null vector \(u\) of \(A(\lambda_i)\) and an index \(j\) of highest degree among its nonzero components. Vary \(A\) by
\[
                  \dot A(z)=\frac{A(z)u\,e_j^t}{z-\lambda_i},
\]
where \(e_j\) here is a coordinate vector. This is polynomial and respects the column degree bounds. Its determinant differential is \(u_j\det A(z)/(z-\lambda_i)\), nonzero at just the desired node by simplicity of the roots. Thus the dimension on this open is \(aR+a^2-R\).

Passing to the projective left null lines at the nodes loses at least \(a^2+\mathsf C(d)\) parameters. In fact the right changes of basis \(U\) with entries of degree \(\le d_j-d_i\) in position \(ij\) (negative bound means zero) and invertible diagonal blocks at equal degrees act freely and preserve the left null lines and leading invertibility. Their dimension is \(\sum_{i,j}\max(0,1+d_j-d_i)=a^2+\mathsf C(d)\). Hence the \(x_i\) cost at most \((a-1)R-\mathsf C(d)\) dimensions for fixed nodes. The second-axis calculation is identical. Normalize three common node positions by a fractional linear transformation before constructing the bases, leaving \(R-3\) parameters. The degree lists can be taken in this normalized chart; there are finitely many possibilities. One can ensure the other nodes are finite by choosing among finitely many target charts avoiding the poles (or normalize to three fixed positions on the projective line and then pick one of \(R+1\) possible affine charts). Dominance over the generic pair configurations gives (11).

## Using the double zero and matrix rank

Write \(D(z)=A(z)^{-1}G(z)B(z)^{-t}\). This is a polynomial matrix. Its only potential finite poles occur at the nodes. There each inverse has at most a simple pole; the residue of \(A^{-1}\) has the form \(u x_i^t\), and the residue of \(B^{-t}\) has the form \(y_i v^t\). The separate singularities of \(G(\lambda_i)\) cancel the double-pole term and the two mixed simple-pole terms involving a regular inverse factor. The remaining simple-pole term vanishes because \(x_i^tG'(\lambda_i)y_i=0\). This verifies the polynomial assertion, not merely the one-sided lattice conditions.

The maximum of \(d_j+\deg D_{jl}+e_l\) over nonzero entries is the degree of \(G=A D B^t\). The top-degree coefficient cannot cancel, since the two matrices of leading column vectors are invertible. As \(D\) has rank at least \(k_*\) over \(\mathbb C(z)\), a nonzero minor gives a matching of \(k_*\) nonzero entries. Summing the degree bounds yields
\[
                  k_* v\ge\sum_{j\le k_*} d_j+\sum_{l\le k_*} e_l .
\]
The cross pairs of the first \(k_*\) indices against the rest satisfy
\[
 k_*R-a\sum_{j\le k_*} d_j
   =\sum_{i\le k_*<j}(d_j-d_i)
   \le \mathsf C(d)+k_*(a-k_*),
\]
and similarly on the other axis. Use \(a\le b\) and (11) to obtain (10).

**O.** Failure of (10) excludes that positive increment, not all possible defects with zero increments. No assumption that the nodes are independent of the marked pairs, or that the matrix coefficients are generic, was used.
