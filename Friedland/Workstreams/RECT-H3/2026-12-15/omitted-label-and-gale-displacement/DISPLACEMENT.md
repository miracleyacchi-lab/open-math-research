# Displacement-rank rigidity for the actual Gale product codes

This establishes a necessary constraint on a genuine Gale defect, not unrestricted H3. Use the complementary Gale codes of CODES and the alternating form of HIGHER_RANK, at the starting repository commit. We temporarily write \(H_{\rm Gale}\subset\mathbb C^r\) for the generic \(h\)-plane \({\rm row}\,\Gamma\), \(h=r-c\), to distinguish it from the contact-span dimension \(H\).

Let \(U\subset H_{\rm Gale}^{\perp}\), \(V\subset H_{\rm Gale}\) be full-spark codes of dimensions \(p,q\ge1\), and let \(d=r-p-q\). Write \(\mathcal D=(U\cdot V)^\perp\) for the multipliers under coordinatewise products. This research removes the previous \(d\le3\) restriction from the maximal-product dimension test.

**Theorem.** If \(d=0\), then \(\mathcal D=\mathbb C\mathbf1\). If \(0<d<\min(h,c)\), set \(K=(c-d)(h-d)\). For a generic \(H_{\rm Gale}\), uniformly for all the indicated \(U,V\),
\[
 \dim\mathcal D\le\max\{1,\min(d+1,r-K-1)\}.
\]
In particular \(K>r-3\) gives \(U\cdot V=\mathbf1^\perp\). These are ordinary (complex) generic statements, uniform over \(U,V\) depending on the marks and on \(\Gamma\).

## 1. Multiplicity and the exact displacement rank

Take a nonconstant \(z\in\mathcal D\). For any occurring value \(\lambda\), put \(J=\{i:z_i\ne\lambda\}\), \(j=|J|\). Then \(D_{z-\lambda}V\subset U^\perp\) is supported on \(J\) and has dimension \(\min(j,q)\). The subspace of \(U^\perp\) supported on \(J\) has dimension \(\max(0,j-p)\), by the full-spark rank of \(U\) on \(J\). Thus \(j\ge p+q\), so every equality class of \(z\) has size at most \(d\). This settles \(d=0\). It also gives \(\dim\mathcal D\le d+1\): for dimension \(z_0\ge2\) impose equality on any \(z_0-1\) coordinates, using at most \(z_0-2\) homogeneous linear equations, and find a nonconstant multiplier.

Modulo \(H_{\rm Gale}\) the map \(D_z|_{H_{\rm Gale}}\) has rank at most \(d\). Indeed the image of \(V\) there lies in \(U^\perp/H_{\rm Gale}\) of dimension \(c-p\), and at most \(h-q\) more dimensions come from a complement. In the chart \(H_{\rm Gale}=\operatorname{graph}(M)\), \(M\) a \(c\times h\) matrix, this is the displacement matrix \(\operatorname{diag}(z_{\rm last})M-M\operatorname{diag}(z_{\rm first})\).

## 2. Zero rectangles do not weaken determinantal codimension

Fix an equality partition. It forces pairwise row-disjoint and column-disjoint zero rectangles of sizes \(\alpha_j\times\beta_j\), with \(\alpha_j+\beta_j\le d\). At every other entry, the displacement is an independent free entry of \(M\) times a nonzero scalar. Let \(\mathcal Z\) be this coordinate subspace of matrices.

Factor a rank-at-most-\(d\) matrix as \(A B\) with inner dimension \(d\). For one zero rectangle, on the stratum where its \(\alpha_j\) rows of \(A\) have rank \(u\), the cost in factor space is
\[
 (\alpha_j-u)(d-u)+u\beta_j
 =\alpha_j\beta_j+(\alpha_j-u)(d-u-\beta_j)\ge\alpha_j\beta_j .
\]
Distinct blocks use disjoint factor variables, so their costs add. Every matrix of rank at most \(d\) has a factorization with \(A\) of column rank \(d\), by extending its column span, and the action \((A,B)\mapsto(Ag,g^{-1}B)\) then gives a free \(d^2\)-dimensional orbit in that fiber. Therefore the dimension of the image inside \(\mathcal Z\) is at most \(d(c+h)-d^2-\sum_j\alpha_j\beta_j\). Since \(\dim\mathcal Z=ch-\sum_j\alpha_j\beta_j\), the displacement condition has codimension at least \(K\) for each fixed set of distinct class values.

There are at least three classes because \(d<\min(c,h)\) and \(c+h=r\). The differences may be written as homogeneous brackets of points of \(\mathbb P^1\); a common Möbius transformation only changes row and column scalings of the displacement matrix. Normalize three classes, allowing the projective point at infinity in the bracket model. For \(\lambda\) classes the incidence thus uses at most \(\lambda-3\) value parameters. For each of the finitely many partitions with \(\lambda-3<K\), its bad \(M\) has nondense image. Hence every nonconstant multiplier for a generic \(M\) has at least \(K+3\) classes. Choose the multiplier constant on \(z_0-1\) coordinates as above, to obtain \(K+3\le r-z_0+2\), or \(z_0\le r-K-1\). This proves the theorem.

## 3. Consequence for real tangent defects with one contact direction per label

In this section \(H=\dim\sum_i J_i\) is again the *contact* span dimension. If \(m=\dim J_i=1\), a general projected true-dependence tuple spans those lines, so \(q=H\) and the exact local relation dimension gives
\[
 \dim\sum_i F_i\otimes J_i
 =p(E-p)-(\nu+hp-rs+rj)
 =r-\nu-\sigma-(c-p)(E-p).
\]
Here \(p-s+j=L-1\) and \(rL=cE+\sigma\) were used. Thus \(\dim\mathcal D=\nu+\sigma+(c-p)(E-p)\). In the maximal-product region of the theorem, this is one. Any hypothetical defect therefore has \(p=c\), \(\nu=1\) and \(\sigma=0\). In particular the \(p<c,m=1\) branch is excluded under the stated numerical rank test. The full-support perfect exception has not been excluded by this argument. Nor does this result prove that the rank test holds for all noncontained defects.

More generally, the alternating form in HIGHER_RANK has radical of dimension at least
\[
 \max\{sq+(p-s)s',\ r-\max(1,\min(d+1,r-K-1))\}
\]
under the same rank hypotheses, not the sum of the two bounds. This uses actual label tensors, not an assumption of independent generic product codes unrelated to the tangent system.
