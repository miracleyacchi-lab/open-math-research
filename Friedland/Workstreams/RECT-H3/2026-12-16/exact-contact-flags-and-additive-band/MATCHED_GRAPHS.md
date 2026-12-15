# Matched graph expansion up to a linear ratio, with all widths

**M.** For all sufficiently large \(a\), strict H3 holds throughout
\[
                  Q=E/L\ \le\ a/1000
\]
with no aspect bound. This strengthens the bounded-ratio result by allowing a growing number of layers, including full Gale support. The constant is a convenient sufficient one. It does not treat arbitrary larger \(Q\).

Use the pinned [graph quotient proof](https://github.com/miracleyacchi-lab/open-math-research/blob/d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69/Friedland/Workstreams/RECT-H3/2026-12-16/affine-fiber-and-split-global-ranks/GRAPH_QUOTIENTS.md), and the following previous manuscripts under Friedland/Workstreams/RECT-H3 at fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9: 2026-12-15/quadratic-aspect-and-primitive-negative-path/QUADRATIC_ASPECT.md, full-support-plane-compression-and-actual-periods/LINEAR_Q.md, first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md, linear-50-and-global-negative-packets/LONG_RADIAL.md (latter three also under 2026-12-15), and 2026-12-16/complete-short-axis-and-unbounded-ratio-three/GROWING_KAPPA_THREE.md §§1–2 at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69. We invoke the actual geometric inequalities and plane correction, **not** the earlier aspect-dependent conclusions outside their stated ranges.

Suppose there is a sequence of counterexamples with \(a\to\infty\). The all-bounded-ratios result in this packet allows us to assume \(Q\to\infty\), and QUADRATIC_ASPECT gives \(b/a\to\infty\): any bounded subsequence of either parameter would be covered for large \(a\). Put \(A=a-1,\ B=b-1,\ N=ab,\ r=R,\ q=\lfloor E/B\rfloor,\ \ell=E-qB\). We have \(q/Q\to1,\ L/b\to1,\ (E+1)/N\le.001+o(1)\). Thus \(c/L>N/(E+1)-1>990,\ C_*=c/(c-L)<1.002\) eventually.

Use the genuine contact spaces \(S=\sum J_i\) of dimension \(H\) in the radial quotient \(V\), and \(Z=S^\perp\) of dimension \(p_Z=E-H\). In both support cases \(B_i=K_i^\perp\cap S\) in the projective tangent coordinates and \(s_Z=\dim(Z\cap K_i)=p_Z-w\); see LINEAR_Q. At \(p=c\) the cited refinement applies since \(s=c-w\ge c-L>1\). The radial upper bound and baseline give
\[
 (c-w)H\le rm-\nu-\sigma\le c Qm ,
\]
where \(r=cQ+\sigma/L,\ m\le L\). In particular
\[
 H\le1.002 Qm,\qquad
 p_Z\ge Q\left(w+j-\frac{wm}{c-w}\right)\ge .998 Qw.
\]
The second estimate uses \(m+w+j=L\). For \(M=\dim(S\cap U_i)\) at the actual labels, symmetry makes \(M\) common, and
\[
       M\ge m-A,\qquad z:=B-M=w-A+\dim\pi_1B_i\le w .
\]
These follow directly by taking the pure second part of \(B_i\). We have \(w>0\).

## 1. Large contacts via simultaneous paired blocks

Write \(q=2n+h\) with \(h\in\{2,3\}\). Split a model quotient \(V\) into \(n\) blocks of dimension \(2B\) and one last block of size \(hB+\ell<4B\). In each paired block we realize **five** test \(B\)-planes generic there up to a change of coordinates, and in the last block **sixteen** generic test \(B\)-planes. The row cost is at most \(5n+68\le a\) eventually.

For a pair take two base first rows mapping \(Y\) onto the respective copies of \(Y/\mathbb C y_0\) with fixed nonzero \(y_0\). The two corresponding radial labels kill their own kernel lines and are tests. Each of three more tests is the graph of an arbitrary general isomorphism \(T\) from the first copy to the second. Add one private row mapping to the second copy by a lift of \(T\) acting diagonally by zero on \(\mathbb C y_0\) and by \(T\) on a fixed complement; general \(T\) has simple nonzero spectrum. Use the genuine eigenbasis products of the graph quotient proof to impose this private row. The first factor equal to the first base row plus the private row, with second mark \(y_0\), now supplies the test radial; its pure arm projects precisely to the graph. All five test radials are independent by their first factors and extend to a genuine radial basis as in that proof. This realizes generic five-plane tuples up to coordinates: the first two complementary planes can be made coordinate planes and each other generic plane is a graph, with simple nonzero spectrum a dense open. The last block uses the independent-planes construction of the graph quotient proof, on at most \(4(1+16)\) rows. All blocks use disjoint first rows with the same \(Y\); unused rows are killed by radial bases. Thus the construction is simultaneous. Failure of the required \(H\)-plane incidence with these tests in the model proves generic failure as explained in the graph quotient proof. In particular, the following local dimension counts are imposed only at this specialization, not by declaring a generic quotient block-diagonal.

Suppose some \(H\)-plane in the model has intersections of dimension at least \(M\) with all the tested planes. In a paired block let \(H_j\) be its intersection dimension with that whole block. Then \(H_j=2M+t_j\), \(t_j\ge0\), by the first two tests. The Schubert incidence inequality for the five planes implies
\[
  5M(z-t_j)\le H_j(2B-H_j)=(2M+t_j)(2z-t_j).
\]
When \(z-t_j<0\) this inequality is automatic. Consequently \(Mz\le(3M+2z)t_j-t_j^2\), giving
\[
                   t_j\ \ge\ \tfrac15\min(M,z).
\]
The block intersection spaces sum directly inside the candidate plane, so \(\sum H_j+H_*\le H\) where \(H_*\) denotes the last-block intersection dimension.

If \(m>20a\), then \(M>.95m\). For \(M\le B/2\), it follows that \(H\ge2.2 n M\ge(1.045-o(1))Qm\), contradicting the upper bound. For \(M>B/2\), put \(p_*=hB+\ell-H_*\). The last block gives \(16M(p_*-z)\le H_*p_*\le4B p_*\), hence \(p_*\le2z\). Therefore
\[
 p_Z=E-H\le\sum_{j=1}^n(2B-H_j)+p_*
       \le (1.8n+2)z \le(.9+o(1))Qw,
\]
also impossible. Each use of Schubert dimension is the elementary Grassmannian count of the graph quotient proof. All finitely many forbidden intersection dimensions can be avoided simultaneously.

## 2. Small contacts by genuine moving-plane compression

Now \(m\le20a\). Here \(s_Z=E-H-w=(1-o(1))Qb\), so \(2m\,s_Z>H w\) for large \(a\). Apply the plane selection and moving-radial proof of LINEAR_Q and G66 §2 with scalar nullity \(2m\). Explicitly choose \(a\) labels and distribute \(H+2m\) selected directions as evenly as possible over their actual \(B_i\). The total available is \(a(m+j)\ge H+2m\); each local size is at most \(\lceil(1.002Q+2)m/a\rceil=O(a)<b-a\). The cited plane-selection argument gives independent lifts modulo the selected radials. Keep a basis of their projected span and \(2m\) further vectors. The scalar nullity is now exactly \(2m\), and \(2m\,s_Z>Hw\) forces a nonzero projected tensor relation with coefficients in the actual \(Z\cap K_i\). The moving-subspace correction applies to \(Z\) at both supports; selected independence gives a nonzero outside tuple, and its span dimension \(e\) is at most the scalar nullity. The generic choices preserve the symmetry of the outside labels, as in the cited arguments.

In LONG_RADIAL (3) take \(R_0=r-a,\ N-R_0=E+a\), \(e\le40a,\ q_{\rm old}\le e+a\le41a\). Then \(R_0>.98N\), \((a-.99a)(b-.99a)>E+a\) eventually, so the rank floor exceeds \(.99a\). The left side exceeds \(.48a^2 b\). The right side is bounded by
\[
 (E+2a)(41a)+a(40a)^2/4\le(.041+o(1))a^2b ,
\]
using \(Q/a\le.001,\ b/a\to\infty\). This contradiction closes the growing-ratio claim. As before the full tangent minor gives the literal integer-grid witness by coordinatewise interpolation.

**O.** This proof does not remove all restrictions on \(Q/a\) or treat every small first dimension. No finite experiment enters the argument.
