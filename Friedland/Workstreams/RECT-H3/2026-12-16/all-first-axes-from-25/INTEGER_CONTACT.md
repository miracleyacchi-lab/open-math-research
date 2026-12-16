# Exact integer contact elimination using both balanced graphs

**M.** This is a single-format sufficient test in the genuine long-third H3 setting. It is used in the accompanying finite cover. Assume \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2,\ c>L,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r>3b,\ r\ge2L\). Set \(A=a-1,\ B=b-1,\ D=c-L,\ \sigma=rL-cE\).

Use the actual-contact setup of FIRST_1000 (F1) §§1–2 and the exact inequality of EXACT_CONTACT_FLAG §3, at e4a9da0519249347ba7059daf27d2121e06b2634 under 2026-12-16/small-axis-and-width-free-reductions and exact-contact-flags-and-additive-band. Use also BALANCED_HESSIAN §§3–4 (genuine graph blocks and compressed planes) and SIXTYFIVE §1 (full-spark submersion). None of their numerical axis thresholds is applied below. Here are all extra optimizations and integer tests, corresponding to functions submax, armbound and contact in the replay.

## 1. One interval per contact dimension

Under a genuine defect, \(S=\sum J_i\) has dimension \(H\), the \(J_i\) have dimension \(m>0\) and projective velocity projection ranks \(n_1,n_2\). Write \(Z=S^\perp\), \(w+g=E-H=\dim Z,\ g=\dim(Z\cap K_i)>0,\ m+w+j=L,\ w>0,\ j\ge0\). The positive corank is \(\nu\). These statements hold at both support types since \(c-w>1\).

For each \(1\le m<L\) put
\[
 w_*=L-m,\quad K=\lceil E/B\rceil,\quad
 \delta_*=(\min(m,B)+K-2-B)_+,\qquad
 H_*=\min\left(E-1,\left\lfloor\frac{rm-1-\sigma-(m-\delta_*)(E-w_*)}{D+\delta_*}\right\rfloor\right),
 \quad g_*=\max(1,E-H_*-w_*).
\]
Then \(w\le w_*,\ H\le H_*,\ g\ge g_*\). Indeed the exact flag gives
\[
 g(m-\delta)\le rm-\nu-\sigma-(c-w)H,\qquad
 0\le\delta\le\delta_*\le m
\]
by using the second projection and \(K\le a\le b\). Substituting \(\delta_*\) and \(w_*\) weakens this since \(g=E-H-w\). Rearranging gives the displayed bounds. Reject \(m\) if \(H_*<m\).

**Selected old pairs.** Take
\[
 e=\lfloor H_* w_*/g_*\rfloor+1,\quad z=\lceil(H_*+e)/m\rceil.
\]
Reject \(m\) if \(z\le a,\ e<a,\ e(a+b-e)\le r-z,\ \lceil(H_*+e)/z\rceil\le b-z\).
Indeed \(eg>Hw,\ H+e\le z(m+j)\) and the ceiling bound also holds for \(H+e\). The selected-count variation of F1 (4) produces a nonzero annihilator on \(r-z\) old pairs at a full-spark coefficient list of dimension \(e\). SIXTYFIVE §1 gives a surjective differential at every such list: the displayed product inequality is precisely its smaller-root test. This does not require comparing independently sampled contacts.

## 2. Integer projections without averaging the block sizes

For the first projection let \(M=\dim(S\cap U_i)\) with \(U_i\) the pure second arm of dimension \(B\). Then \(n_1\ge m-M\). In bounding this difference one can use \(M'=\min(M,m)\), since the intersection dimension need only be bounded **below** in the argument that follows.

Put \(d=\lceil E/(2B)\rceil,\ k=\lfloor a/d\rfloor\) and partition \(E\) into \(d\) integers \(u\) differing by at most one. If \(k<2\) or the smallest \(u\) is at most \(B\), use only \(n_1\ge(m-B)_+\). Otherwise use \(k\) test rows per block and distribute the remaining \(a-dk\) rows one apiece to distinct blocks, giving test counts \(l=k,k+1\). This assignment is free: the genuine construction in BALANCED_HESSIAN §3 uses precisely \(l\) rows in a block with \(l\) general test arms and imposes no constraint on other blocks. It realizes the quotient by a radial basis. Thus the same closed intersection conditions hold with a specialization of the unknown \(H\)-plane, and still require for some nonnegative integers \(h_u\) summing to at most \(H_*\) (each occurrence counted separately)
\[
   lM'(u-B-h_u+M')\le h_u(u-h_u),\qquad 0\le h_u\le u.              \tag{G}
\]
One may take \(h_u\) to be the dimension of the specialized intersection with the block. Equivalently this follows by the same Grassmann incidence for the \(l\) independently general \(B\)-planes there.

For \(0\le x\le\min(m,B)\), let \(h(x,u,l)\) be the least integer \(h\in[0,u]\) satisfying
\[
                 h^2-(u+lx)h+lx(u-B+x)\le0 .
\]
This is the rounded-up smaller root: \(u\) satisfies the inequality. It is nondecreasing in \(x\): for fixed \(h\), the left incidence cost \(lx(u-B-h+x)_+\) is nondecreasing. In the program both the inequality at \(h\) and strict failure at \(h-1\) are checked by integer arithmetic, as are the bounds on \(h\). The square root only suggests the candidate.

Sum these minima over the blocks, adding an extra test row where it increases a minimum the most, i.e. choosing the largest \(a-dk\) increments \(h(x,u,k+1)-h(x,u,k)\). This is the maximum over the admissible distributions; a necessary inequality holds for **every** such distribution by separate specializations. The resulting sum is nondecreasing in \(x\). Let \(x_*\) be the largest tested integer with this sum at most \(H_*\), found by binary search. Then \(M'\le x_*\), so \(n_1\ge m-x_*\). Do the same after swapping the two axes for \(n_2\). Write \(l_1,l_2\) for the resulting lower bounds; if \(l_1>A\) or \(l_2>B\), reject \(m\).

## 3. Compressed Hessian exit

Let \(e_0\) be the greatest integer \(0\le e_0<A\) with \(e_0(L-e_0)\le r-1\). Use
\[
 t=\min\left(m,\left\lceil e_0 g_* /(L-m)\right\rceil-1\right).
\]
Only when \(t>0\) pursue this exit. For \(x+y\ge m\) put \(i=\min(x,t),\,j'=\min(y,t)\) and
\[
 T_t(x,y)=ij'-\binom{i+j'-t}{2}.
\]
The quantity is nondecreasing in either entry since increasing \(i<t\) by one adds \(t-i\), and similarly for \(j'\). Define
\[
 T_*=
 \begin{cases}
 T_t(l_1,l_2)&l_1+l_2\ge m,\\
 \min\{T_t(l_1,m-l_1),T_t(m-l_2,l_2)\}&l_1+l_2<m .
 \end{cases}
\]
This lower-bounds \(T_t(n_1,n_2)\): the ranks sum to at least \(m\), so in the second case reduce to sum \(m\). On that line \(T_t(x,m-x)\) increases weakly up to the midpoint and is symmetric. Indeed while the second argument is truncated this follows by monotonicity, and once both are untruncated the binomial term is constant and the product increases up to the midpoint.

Take \(e_1=\lfloor t(L-m)/g_*\rfloor+1\). If \(e_1\le e_0\) and \(e_1\le T_*-H_*+m\), then reject \(m\). In fact SIXTYFIVE §1 gives submersion for \(A,B,r-1,e_1\), and \(e_1\le T_t(n_1,n_2)-H+m+j\). The compressed Hessian incidence in BALANCED_HESSIAN §4 therefore requires \(e_1g\le t(L-m)\), contrary to construction.

If every integer \(m\) is rejected, the assumed genuine defect is impossible. This criterion alone makes no assertion on instances at which it stops with an unrejected \(m\).
