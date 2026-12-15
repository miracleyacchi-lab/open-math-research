# The inclusive upper boundary, by actual tangent spaces

**Theorem (M).** Over \(\mathbb C\), for all \(4\le a\le b<c=(a-1)(b-1)\),
\[
 \operatorname{grank}(a,b,c)=c+1=\left\lceil\frac{abc}{a+b+c-2}\right\rceil .
\]
The integer grid \(\{0,\ldots,2abc\}\) contains a witness of full actual critical tangent rank. The official H3 Lean statement uses strict \(c<(a-1)(b-1)\); this is its adjoining inclusive boundary, not an enlargement of the residual box.

**Proof.** Write \(A,B,C\) for the vector spaces, \(L=a+b-2\), and \(r=c+1=ab-L\). Then \(L+c=ab-1\), so \(abc/(L+c)=c+c/(ab-1)\) and \(0<c/(ab-1)<1\).

Mark general rank-one factors \(x_i\otimes y_i\otimes z_i\) for \(1\le i\le r\), and put \(W=\langle x_i\otimes y_i\rangle\subset A\otimes B\). The marked pair products can be independent. For each fixed \(i\), quotient by the genuine pair tangent \(U_i=x_i\otimes B+A\otimes y_i\). The quotient is \((A/{\mathbb C x_i})\otimes(B/{\mathbb C y_i})\), of dimension \(c=r-1\). The other \(r-1\) pair products span it generically: in coordinates with \(x_i=e_1,\ y_i=f_1\), choose the other products to be \(e_j\otimes f_k\) for \(2\le j\le a,\ 2\le k\le b\). These tests are finitely many nonempty Zariski opens of one irreducible marked-pair space, so hold simultaneously. In particular \(U_i+W=A\otimes B\) for every \(i\), and \(\dim W=r\) on the common open.

The genuine full tangent sum contains \(W\otimes C\). Modulo it, the contribution of the pair arms at point \(i\) is the whole \(((A\otimes B)/W)\otimes z_i\). Since the \(z_i\) span \(C\) generically, these quotient contributions span the whole remaining space. Thus the addition map of \(r\) rank-one cones has surjective differential at some mark. It is dominant and its image contains a Zariski open, giving generic rank at most \(r\). The dimension bound for the addition of \(r-1\) affine rank-one cones is \((r-1)(L+c)<abc\), so that map cannot be dominant and the generic rank is precisely \(r\).

A nonzero \(abc\)-square minor of the literal addition differential has total degree at most \(2abc\) in the input coordinates. Its integer coefficients and coordinatewise polynomial interpolation give a nonzero value on the indicated bounded integer grid. No classification of lower secants is assumed. The same generic rank value at this boundary also appears in Chiantini–Ottaviani, [On generic identifiability of 3-tensors of small rank](https://arxiv.org/abs/1103.2696).
