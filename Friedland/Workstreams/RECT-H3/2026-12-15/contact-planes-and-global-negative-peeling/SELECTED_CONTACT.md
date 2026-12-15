# Common directions among a selected block: a quantitative contact obstruction

Use strict H3 and write \(N=ab\), \(L=a+b-2\), \(r=\lceil abc/(L+c)\rceil\), \(E=N-r\) and \(d=E-L\). At a generic defect let \(P\subset W\) be the right Gale span, \(p=\dim P\), \(D=E-p\), \(w=p-s\), \(B_i=P^\perp\cap K_i^\perp\), \(\dim B_i=m+j\) as in the contact paper, and \(\epsilon=D-m-j\). Thus \(\epsilon\) is the codimension in \(P^\perp\) of \(B_i\). Assume \(d>0\).

For any integer \(2\le t<a\), put \(e=t-1,\ R_0=r-t\), and suppose the auxiliary submersion hypothesis holds:
\[
 R_0\ge e,\qquad
 2K(R_0-e+1)>eN+(e-1)R_0,\quad
 K=\min\{1\le k\le a:\ k(a+b-k)>R_0\}.
\]
In particular the simpler condition \(2R_0(R_0-e+1)\ge e(a+b)(N+R_0)\) suffices. Then
\[
  (t-1)d>L-1\quad\Longrightarrow\quad D\le t\epsilon+2(t-1).       \tag{A}
\]
This uses neither boundedness of \(P\) nor a fixed value of \(p\). The choice of \(t\) is allowed for arbitrary dimensions satisfying the displayed tests. It is not sufficient to exclude all defects.

## Proof

Fix any \(t\) labelled points and let \(Y=\bigcap_{i=1}^t B_i\subset P^\perp\). It has \(\dim Y\ge D-t\epsilon\). Suppose \(\dim Y>2(t-1)\). Via the injective identification of \(K_i^\perp\) with the projective pair tangent at the \(i\)-th point, the subspace of directions whose first velocity belongs to \(\operatorname{span}(x_1,\ldots,x_t)/\mathbb C x_i\) and whose second velocity belongs to \(\operatorname{span}(y_1,\ldots,y_t)/\mathbb C y_i\) has dimension exactly \(2(t-1)\). Thus a general common line in \(Y\) avoids these subspaces simultaneously. Write \(X_i\) for an ambient affine tangent lift of this line at label \(i\).

The \(X_i\) are independent modulo the selected radials. In a putative dependence, project first modulo \(\operatorname{span}(x_1,\ldots,x_t)\). The selected \(y_i\) are independent, so every coefficient with a first velocity outside the selected span vanishes; projecting on the other side kills every coefficient with a second velocity outside its selected span. Each coefficient is of at least one type. This approach is necessary: a generic line common only to the selected labels cannot be permuted through arbitrary other selected sets without changing the line.

Modulo all radials the \(t\) images span just the one common line. Their space of relations is an \(e\)-plane, and the coefficients of those relations in the \(r-t\) unselected radials have full row rank by the independence just proved. In fact every \(e\) columns are independent at a general point. Permuting only the unselected labels preserves \(Y\) and the family of choices: use the projective bundle of its lines over the irreducible generic constant-rank open. Hence any specified full minor is nonzero generically if one is. This is independent of scaling the lifts and of changing the row basis of their relation space.

Now apply the dimension argument of the [dual Gale submersion theorem](../non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md), in its version with chosen tangent lines, with \(q=1\). For clarity, the parameters above the \(rL\) pair dimensions are at most \(t(L-1)\) for chosen projective tangent directions, \(e\) for their relation plane in dimension \(t=e+1\), and \(er\) for the affine coefficients on the radials. The \(eN\) relation equations have surjective derivative by varying just the unselected pairs and their coefficients, by the stated test and full spark. So
\[
 t(L-1)\ge e(E-1).
\]
This implies \((t-1)d\le L-1\), which contradicts the left side of (A). Therefore \(D-t\epsilon\le2(t-1)\).

For \(p<c\), the prior movement estimate of the [all-ranks band](../non-equality-routing-and-bounded-obstructions/ALL_RANKS_BAND.md) also gives \((r-w)(D-m)\le hD-\nu-\sigma\), where \(h=r-c\). In the situation of (A) it follows that
\[
 (r-w-th)D+t(\nu+\sigma)+t(r-w)j\le2(t-1)(r-w).
\]
No assumption of independent generic contact spaces is made. For \(\epsilon=0\) and \(r>5L+11\), the previously proved [common tangent theorem](../diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT.md) is stronger and should be used instead.


## Exact comparison on one numerical signature

As an illustration of the new inequality, put \((a,b,c)=(50,50,500)\), \(p=261,\ k=41,\ s=239,\ j=38,\ \nu=1\) as a hypothetical numerical signature. Then \(r=2091,\ E=409,\ L=98,\ d=311,\ D=148,\ \epsilon=72\). For \(t=2\), \(R_0=2089,\ K=30\); the submersion condition holds, and \((t-1)d>L-1\). But \(t\epsilon+2(t-1)=146<148\), so this signature cannot occur. This is not a counterexample to any prior theorem, nor an assertion that the signature satisfied every previous necessary condition.
