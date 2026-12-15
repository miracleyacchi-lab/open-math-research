# Actual upper interpolation with arbitrary omitted colors

Work over \(\mathbb C\). Let \(N=ab,\ L=a+b-2,\ E=N-r\), and use the projected pure second-direction arms in \(W^*=(A\otimes B)/\langle R_i\rangle\), \(R_i=x_i\otimes y_i\), of the preceding lower-pencil note.

## M. Upper interpolation at every integer base

Let \(k\ge1,\ e\ge1,\ 0\le q\le e\) be integers, and set
\[
                   t=ke+q,\qquad D=(k+1)b-E.
\]
Assume
\[
 a\ge k(q+2)+3,\qquad t\le\min(b,r),\qquad 0\le D,\qquad eD\le(e-q)b .
 \tag{U}
\]
Then the \(t\) selected actual pure second-factor arms, weighted respectively by appropriate auxiliary \(e\)-vectors, are independent modulo the \(r\) genuine radial products tensored with the full auxiliary space. The last condition is \(tb\le eE\). Consequently at a generic defect the true contact quantities satisfy \(t(m-n)\le eH\), where \(n\) is the first projection rank, \(m=\dim J_i\), and \(H=\dim\sum J_i\).

Address \(k=0\) separately if desired; it is not used here. Choose the \(t\) distinct \(t\)-th roots of unity \(\theta_i\), with selected second factors distinct coordinate columns. In the first factor reserve coordinates given by the monomials
\[
 X^{je},X^{je+1},\ldots,X^{je+q+1}\quad(0\le j\le k-1), \qquad
 X^{ke},X^{ke+1},\qquad w^*.
\]
Even if some functions coincide, allocate the indicated coordinates separately. The selected first factor \(x_i\) has the indicated evaluations at \(\theta_i\) in these monomial coordinates and zero last coordinate. Let \(w\) be the last coordinate unit vector. Any unlisted coordinates may be zero on these selected labels. Give the selected labels the auxiliary code factors \((1,\theta_i,\ldots,\theta_i^{e-1})\).

Choose once \(e\) distinct palette nodes from the \(t\) roots; this is possible since \(t\ge e\). At each column choose \(q\) omitted palette nodes and put \(Q(X)=\prod_{\lambda\ {\rm omitted}}(X-\lambda)\). At a nonselected column use quotient functionals with polynomial parts
\[
              Q,\ X^eQ,\ \ldots,\ X^{(k-1)e}Q,\ X^{ke},
\]
and add \(w^*\) to the last functional. At a selected column \(i\), multiply **every polynomial part** by \(X-\theta_i\), again adding \(w^*\) to the last functional unchanged. This stays within the allotted monomial coordinates and kills the own first vector \(x_i\). In every column the first \(k\) functionals are supported on their own independent reserved coefficient slots, with nonzero polynomial part, and the last one is independent because of its \(w^*\) component. In each nonselected column, take \(a-k-1\) actual coordinate-column radial products from a basis of the common kernel. In each selected column use its own radial product plus \(a-k-2\) actual products from a complementary basis of that kernel. Thus the baseline uses exactly \((a-k-1)b\) independent actual radial pairs, and every actual quotient coordinate here is realized by the listed pairs.

In a nonselected column, write an annihilator of the selected pure rows using polynomials \(u_0,\ldots,u_{k-1},h\) of degree \(<e\), the last polynomial corresponding to the \(w\) direction. The condition is exactly
\[
       Q(X)\left(\sum_{j=0}^{k-1}X^{je}u_j(X)\right)
                 +X^{ke}h(X)\equiv0 \pmod{X^t-1}.
\]
The first summand already has degree at most \(q+ke-1=t-1\). Therefore the low-degree polynomial \(\sum X^{je}u_j\) is determined uniquely, and exists if and only if \(Q\) divides the unique remainder of \(X^{ke}h\). Because the roots \(\lambda\) of \(Q\) are distinct \(t\)-th roots, this divisibility means exactly \(h(\lambda)=0\) at the omitted palette nodes (the factor \(\lambda^{ke}\) is nonzero). The quotient polynomial then has degree \(<ke\), as required. This proves that the annihilator has dimension \(e-q\), the \(t\) pure rows are independent, and their available auxiliary evaluations on \(w\) are the annihilators of precisely the omitted palette colors. In a selected column, the other \(t-1\) projected rows are the identical corresponding subset of nonselected rows scaled by the nonzero factors \(\theta_\ell-\theta_i\), for the same \(Q\). Thus they are independent, and every one of the same \(e-q\) evaluations on \(w\) remains available. When \(q=0\), all colors are available throughout.

Across the \(b\) columns, choose the \(q\) omissions by consecutive chunks of \(q\) in a single cyclic list of the \(e\) colors. Every palette color is omitted at most \(\lceil qb/e\rceil\) times, hence retained in at least \(b-\lceil qb/e\rceil\ge D\) columns by (U). Append \(D\) actual radial products with common first factor \(w\), using second columns from any \(b\times D\) matrix with every \(D\) rows independent. In a relation among their auxiliary copies modulo all baseline radial and pure rows, use the retained coordinate eval for each color. It gives \(D\) independent tests on that color's coefficients in the new radial labels. All coefficients vanish. This realizes exactly \(r=(a-k-1)b+D\) genuine pairs. The nonzero joint minor proves generic independence. Restrict each pure arm to its \(m-n\) dimensional actual contact subspace, which lands in the \(H\) dimensional common contact span, tensored with its code factor, to obtain \(t(m-n)\le eH\).
