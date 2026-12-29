# Three-factor largest-axis endpoint and exact unbalanced rank law

Mathematical elementary synthesis, not a Lean check. This uses only actual quotient tangents and does not import the V24 boundary theorem. It is not a claim of novelty.

Let \(A,B,C\) have positive dimensions \(a,b,c\), and assume \(a\le b\le c\). Set \(N=ab,\ L=a+b-2\), and write \(T_r\) for the generic sum of the affine tangent spaces to genuine rank-one tensors at \(r\ge1\) marked triples. If \(r\le\min(c,N)\), then
\[
 \dim T_r=rc+r\min\{L,N-r\}. \tag{1}
\]
At \(r=N-L\) the image is the whole \(A\otimes B\otimes C\) whenever \(c\le r\). These facts include the following two regimes.

**Inclusive balanced endpoint.** For \(a,b\ge2\), consider the ordered format if \(c=(a-1)(b-1)=N-L-1\ge b\). Here
\[
 \frac{abc}{L+c}=c+\frac{c}{N-1},\qquad 0<c<N-1.
\]
Thus its true floor is \(c\) and its true ceiling is \(c+1=N-L\). Equation (1) makes the floor sum independent. The second statement makes the ceiling sum full. Consequently this endpoint has expected dimension at all ranks.

**Exact unbalanced tail.** For \(c\ge N-L\), put \(q=\min(c,N)\). Equation (1) gives
\[
 \dim T_r =
 \begin{cases}
 r(L+c) & r\le N-L,\\
 r(N+c-r) & N-L<r<q,\\
 Nc & r\ge q .
 \end{cases}
\]
At coincident endpoints the formulas agree. The description follows by using (1) at \(q\), since \(q\ge N-L\), then adding more points. In this unbalanced regime the strict defects are precisely \(N-L<r<q\): there \(r(N+c-r)<r(L+c)\), and the deficit from \(Nc\) is \((N-r)(c-r)>0\). These defective secant closures equal the determinantal variety of the \((A\otimes B)\) by \(C\) flattening at rank at most \(r\), because they lie inside that irreducible variety and both have affine dimension \(r(N+c-r)\). The first-axis 2 case is entirely covered, since \(N-L=b\) and \(c\ge b\); first-axis 1 reduces to the usual matrix rank dimensions.

## Proof of the actual tangent assertions
Let \(R_i=x_i\otimes y_i\) be the first two-factor products of the generic marked triples. They are linearly independent for \(r\le N\), as one can see by taking distinct coordinate products to witness maximal rank. The radial contribution \(\langle R_1,\ldots,R_r\rangle\otimes C\) has dimension \(rc\). Let \(V=(A\otimes B)/\langle R_j\rangle\), and let \(D_i\) be the image in \(V\) of the two-factor affine tangent \(A\otimes y_i+x_i\otimes B\). It has dimension \(\min(L,N-r)\). In fact before projecting from all \(R_j\), that tangent has dimension \(L+1\) and contains \(R_i\). The remaining \(r-1\) products project to genuine generic rank-one pairs in \((A/\langle x_i\rangle)\otimes(B/\langle y_i\rangle)\), of dimension \(N-L-1\). Their rank there is \(\min(r-1,N-L-1)\), witnessed by coordinates. Thus the intersection of the two-factor tangent with the full radial span has dimension \(r-\min(r-1,N-L-1)\). Subtract from \(L+1\) to get the claim. The finitely many maximal-rank conditions for different \(i\) have a common generic open.

Modulo the radial contribution, the three-factor tangent sum is literally \(\sum_i D_i\otimes z_i\) inside \(V\otimes C\). If \(r\le c\), the \(z_i\)'s are generically independent, so those summands are direct and (1) follows. At \(r=N-L\) we have \(\dim D_i=L=\dim V\) for each \(i\); if \(r\ge c\), the \(z_i\)'s span \(C\), so the quotient sum equals \(V\otimes C\). This proves both assertions. Generic tangent rank is the affine secant cone dimension by Terracini; the projective dimension is one less. No unknown generic-rank input enters either case.
