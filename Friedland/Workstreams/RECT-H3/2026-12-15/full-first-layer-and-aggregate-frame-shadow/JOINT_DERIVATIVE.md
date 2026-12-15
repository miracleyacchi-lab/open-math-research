# Joint-derivative test: eliminating the positive increment without an E gate

**M.** Under the conventions of the polynomial-lattice test, assume a positive increment at \(v\) and either \(v=1\) or \((2K-1)(r-v)>2ab-4\), so the common degree-\(v\) polynomial uses all \(r\) marks. Then
\[
 \begin{split}
 r(v-a)&\le b\left[\max(0,a(v+1)-r)+a/4+r/a\right],            \tag{14}\\
 \text{hence either}\quad v-a&\le b/a+ab/(4r),\\
 \text{or}\quad r(b-a-b/a)&\le E v+5ab/4 .                      \tag{15}
 \end{split}
\]
These conditions exclude **all positive increments**, independently of the deficit \(E/L\), in either of the following unbounded ranges:
\[
 \begin{array}{ll}
 a\ge6,\quad b(1-2/a)>3a-1/4,\quad c\ge2L;                    &(A)\\
 a\ge10,\quad b\ge3a,\quad c>L,\quad
 r(b-a-b/a)>E(L-2)+5ab/4 .                                    &(B)
 \end{array}
\]
In particular (A) includes every \(a\ge8,\ b\ge4a,\ c\ge2L\); only the original strict H3 dimensions are under consideration. The obstruction conclusion is \(e=s+1\) for the actual cut and all its movement consequences, **not** full tangent rank by itself.

## Derivative rank at every mark

Let \(P'=A_v+\langle x\rangle\) for the common \(x\in T_v\) of the increment proof. This space has dimension \(v+1\). The coefficient span of \(G\) is exactly \(P'\). All its coefficients are in \(P'\), the distinct selected poles recover the selected \(F_j\), and any unselected value then recovers \(x\) modulo \(A_v\). For every unselected mark \(i\), \(P'\cap P_i\) is a line: \(A_v\cap P_i=0\), and the nonzero \(G(\lambda_i)\) supplies the line.

This also holds for each selected mark \(j\). First \(A_v\cap P_j=\langle F_j\rangle\) by independence of the other selected marks modulo \(P_j\). Second \(x\notin P_j+A_v\): if \(x=y+a_0\) with \(y\in P_j,\ a_0\in A_v\), then \(y\in T_v\cap P_j\). By the multiplier inclusion proof in the increment manuscript, the coefficient word \(a_{ij}(y)\) on the unselected labels is constant. The term \(a_0\) adds only another constant, whereas the chosen \(x\) has nonconstant coefficient word at every selected index. This contradiction proves the assertion.

At each pair the joint derivative of the forms of \(P'\) has rank \(v\), since its kernel is precisely \(P'\cap P_i\). Its first-axis projection costs at most \(a-1\) dimensions by radial vanishing. Thus the dimension \(f_i\) of the span of the row vectors \(x_i^t G_j\) over all polynomial coefficients \(G_j\) satisfies
\[
                         f_i\ge v-a+1 .
\]
This lower bound uses the **actual** \(P_i\); it would not follow from the existence of an arbitrary interpolating matrix polynomial.

## Counting the second marks

Fix the generic first marks. The space of each possible column of \(G\) in their degree-\(v\) lattice has dimension
\[
 D=\sum_j(v+1-d_j)_+
 \le\max(0,a(v+1)-r)+a/4+r/a .
\]
Indeed the cross-pair estimate (11) at \(q=\#\{j:d_j\le v\}\) gives \(aD\le q[a(v+1)-r]+q(a-q)+r-3\). We may allow \(r\) node parameters after the normalization used in that argument, and \(bD\) parameters for the columns. Each second mark \(y_i\) is orthogonal to all \(x_i^tG_j\) by the radial equations, hence costs at least \(v-a+1\) linear conditions on its own coordinates. Dominance over the second marks gives \(r(v-a+1)\le r+bD\). This proves (14), and splitting the maximum yields (15).

## The two ranges

In (A), \(b>3a,\ r\ge2ab/3\) and \(K>a/2\), since \((a/2)(b+a/2)<2ab/3\). The pole test holds: \(2K-1\ge a\) and \(r-v>(2a-4)b/3>2b\). By (10) with all \(r\) marks, \(K\ge4\) implies
\[
 v-a\ge (r/a)(1-1/K)+r/b-a-2\ge b/2-a/3-2>b/a+3/8,
\]
where the last inequality uses \(b(1-2/a)>3a-1/4\). This rules out the first alternative of (15). The second alternative and \(v\le a+b-4\) imply \(2(b-a-b/a)\le a+b-4+15/4\), the opposite of the size assumption.

In (B), \(r>ab/2\) and \(K>a/3\), since \((a/3)(b+2a/3)<ab/2\). Moreover
\[
 (2K-1)(r-v)>(2a/3-1)(a/2-4/3)b>2ab
\]
for \(a\ge10\) by expansion. Again \(K\ge4\), so \(v-a>3b/8-a/2-2>b/a+1/2\), using \(b\ge3a,\ a\ge10\). Both alternatives of (15) are excluded, as claimed.

**O.** The zero-increment cut and its downstream movement and contact inequalities must still be used; this is not an exclusion of every noncontained defect.
