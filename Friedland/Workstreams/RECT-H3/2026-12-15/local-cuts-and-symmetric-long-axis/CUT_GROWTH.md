# How much can a cut by actual labels lose?

**M.** Use the actual-label notation of the contact cuts, with \(p<c\). This supplement needs no auxiliary submersion hypothesis. Take \(s,w\ge1\), put \(A_v=\langle F_1,\ldots,F_v\rangle\) and
\[
 T_v=\bigcap_{i>v}(P_i+A_v),\qquad \tau_v=\dim T_v-v,\qquad
 \rho=\dim(P_i+P_j)-s\quad(i\ne j).
\]
Here \(\rho\) is a pair increment, unrelated to other uses of that letter. Then for all \(1\le v\le w-1\),
\[
 \tau_0=0,\qquad 0\le \tau_v-\tau_{v-1}\le 1,\qquad
 (2K-1)(r-v)>(v+1)ab-4\ \Longrightarrow\ \tau_v=0,\quad
 K=\min\{k:k(a+b-k)>r\}.                                     \tag{6}
\]
This is a bound for cuts by **actual** labels. No prior auxiliary submersion gate is needed. Since \(T_v\subset P_i+A_v\) for each remaining label and the \(F_i\) together span \(P\), \(\tau_v\le s-1\): equality to \(s\) would make all these spaces coincide and contain all marks in a proper subspace. Also \(\tau_0=0\) since a form in every \(P_i\) kills all first factors. Thus \(s=1\) is immediate and \(w=1\) is vacuous.

Assume \(s,w\ge2\) and write \(t=w-v\). First, \(\sum P_i=P\) and \(\bigcap P_i=0\). Thus \(\rho\ge2\). Indeed if \(\rho=1\), write \(B=P_1\cap P_2,\ C=P_1+P_2\). Every \(P_i\) not containing \(B\) is spanned by its distinct hyperplane intersections with \(P_1,P_2\), hence lies in \(C\). If one such space exists, a space containing \(B\) but not in \(C\) would meet it in dimension only \(s-2\), impossible. Thus either all contain \(B\), contradicting \(s\ge2\), or all lie in \(C\), contradicting \(w\ge2\).

Keep \(j=v\) fixed as the last selected index and put \(I=\{v+1,\ldots,r\}\), \(R=r-v\). Dropping the condition at \(j\) in \(T_{v-1}\) does not change it. Indeed the annihilators of the terms defining it have permutation-symmetric subset ranks in ambient dimension \(p-v+1\), and there are \(r-v+1>p-v+1\) terms. The last rank increment vanishes by submodularity. Also \(A_v\cap P_i=0\) for each \(i\in I\), since any \(v\le w\) other labels are independent modulo \(P_i\) by symmetry and spanning.

For \(x\in T_v\) define \(a(x)=(a_i(x))_{i\in I}\) by
\[
 x-\sum_{k=1}^v a_{ik}(x)F_k\in P_i,\qquad a_i(x)=a_{ij}(x).
\]
The coefficients are unique. The map \(a\) has kernel \(T_{v-1}\) by the dropping argument and takes \(F_j\) to the all-ones word. Thus \(d=\tau_v-\tau_{v-1}\ge0\) and the scalar code \(a(T_v)\) has dimension \(d+1\), full spark by permutations of \(I\).

Let \(\pi\) denote the joint map \(P\to\bigoplus_{i\in I} P/(P_i+A_v)\), and put \(L=\pi(P), L_j=\pi(P_j)\). The dimension of \(L\) is \(p-v-\tau_v<R\). Each coordinate block of \(L_j\) has rank
\[
 b_0=\min(t,\rho-1)\ge1 .
\]
Indeed modulo \(P_i+P_j\) the other \(v-1\) selected labels have rank \(\min(v-1,w-\rho)\), by symmetry fixing \(i,j\) and spanning of this quotient. Subtracting \(\dim(P_i+A_v)=s+v\) from the dimension of \(P_i+P_j+A_v\) gives the formula.

The crucial two inclusions, using coordinatewise scalar multiplication on these vector blocks, are
\[
 a(T_v)L_j\subset L,\qquad a(T_v\cap P_j)L_j\subset L_j .
\]
Vary only \(F_j\) freely in \(P_j\): this is realized by varying its third mark through \(T^{-1}(P_j)\) with the original tensor and all pairs fixed, so \(P,P_i\) remain fixed. All generic ranks persist locally by constant rank on the generic incidence open. Extend \(x\) along the moving \(T_v\), or in \(T_v\cap P_j\) for the second inclusion. Differentiating the displayed coefficient equations modulo the initial \(P_i+A_v\) gives precisely \(\pi(\dot x)=a(x)\pi(\dot F_j)\), establishing both.

In the second inclusion only constant multipliers occur. Otherwise by symmetry one can take such a word with all values distinct: the subcode is permutation-equivariant on \(I\), so if equality at a prescribed pair were forced it would be forced at every pair. Invariance under its diagonal action implies invariance under each individual block projector by polynomial interpolation. Since every block of \(L_j\) is nonzero, this forces \(\dim L_j\ge R\), a contradiction. The constants occur via \(F_j\). Now \(T_{v-1}\subset P_j+A_{v-1}\) and \(P_j\cap A_{v-1}=0\), so
\[
 \dim(T_v\cap P_j)=1+\dim(T_{v-1}\cap P_j)=1+\tau_{v-1},
 \qquad \dim L-\dim L_j=t+1-d .
\]

## Scalarization by a free completion

Suppose now \(d\ge1\). Take a general \((t-1)\)-plane \(B\subset P\). Project each block of \(L\) further to \(P/(P_i+A_v+B)\), now one-dimensional. The resulting scalar code \(L'\) is full spark of dimension \(s+1-\tau_v\ge2\), and the joint projection from \(P\) has kernel \(T_v+B\). Here is the argument, which does not assume that the \(P_i\) are independently general. In \(T_v^\perp\subset P^*\) of dimension \(s+t-\tau_v\), the subspaces \((P_i+A_v)^\perp\) have dimension \(t\), span the ambient space and have symmetric subset ranks. A generic codimension \(t-1\) cut \(B^\perp\) therefore meets them in full-spark lines spanning the whole cut, by the vector Hall argument of the free-cut proof. Equivalently one repeats that argument with \(s\) there replaced by \(s-\tau_v\) and \(w-v\) by \(t\). The generic \(B\) induces a generic cut by the surjection \(P\to (T_v^\perp)^*\). Dualizing proves the assertion.

Write \(L'_j\) for the image of \(P_j\) in \(L'\). It has codimension
\[
 \max(0,\operatorname{codim}_L L_j-(t-1))=\max(0,2-d),
\]
since the kernel on \(L\) is exactly the projection of the general \(B\). Scalar multiplication commutes with the block projections, so \(a(T_v)L'_j\subseteq L'\). If \(d\ge2\), \(L'_j=L'\) and a word with distinct entries in \(a(T_v)\) would leave \(L'\) invariant, impossible by the block-projector argument. Thus \(d=1\). The proof applies to every selected \(j\), with the same completion \(B\) on a simultaneous generic open.

## A rational-curve cost for every positive increment

For general \(x\in T_v\), the words \(z^{(j)}=(a_{ij}(x))_{i\in I}\) for each selected \(j\) have distinct entries, as the coefficient codes have dimension two, are full spark and contain the constants. Multiplication by each word maps the codimension-one \(L'_j\) into \(L'\), so the displacement of \(L'\) modulo itself has rank at most one.

These words must all be fractional linear transforms of a common word \(z\). To see this write \(L'\) as the graph of a matrix \(M\) with \(s'=s+1-\tau_v\) input coordinates and \(R-s'\) output coordinates; every entry of \(M\) is nonzero by full spark. Both block sizes are at least two since \(R-s'\ge r-p+1\ge2\). For any two of the words \(z,z'\), the two matrices with entries \((z_i-z_j)M_{ij}\) and \((z'_i-z'_j)M_{ij}\), using output indices \(i\) and input indices \(j\), have rank one and no zero entries. Their entrywise ratio therefore has rank one. Its two-by-two minors equate the cross ratios of two inputs and two outputs for both words. Match two input values and one output value by a fractional linear map. The cross ratios then force every other output value, and using two outputs and one input forces every remaining input. This proves the assertion, without a coding classification theorem.

The nonzero forms \(x-\sum_j a_{ij}(x)F_j\) belong to \(P_i\), and every coefficient form in this expression belongs to \(W\), the space annihilating all \(r\) radials. Clearing the \(v\) linear denominators produces a nonzero matrix polynomial of degree at most \(v\), with nonzero values at the \(R\) distinct parameters, separately singular at the corresponding old pairs. Every such value has rank at least \(K\) by the projective matrix rank count of DUAL_SUBMERSION applied to all \(r\) generic radials. In the counting incidence retain this lower rank condition, dropping all radial constraints not needed further. Homogenize the polynomial to degree \(v\); up to scalar it costs at most \((v+1)ab-1\) parameters. The \(R\) points of the parameter line cost only \(R-3\) additional parameters, since a change of variables of the homogeneous polynomial allows fixing three of them. Each old pair costs at least \(2K\) independent conditions on its own pair variables once the polynomial and the parameter values are fixed: both factors must lie in the respective kernels of the nonzero matrix. This dimension is too small to dominate the general old pairs if \((2K-1)(r-v)>(v+1)ab-4\). Under this strict inequality the same test holds at every earlier step, proving (6).

**Downstream.** Let \(v_0\) be zero or any certified cut with \(\tau_{v_0}=0\). The actual lines at \(v=w-1\) have rank
\[
 e=s+1-\tau_{w-1}\ \ge\ \max(2, s+1-(w-1-v_0)).
\]
Use this lower bound in (1) of the contact cuts. In particular if \(s-(w-1-v_0)\ge H-m+1\), then \(M_{e-1}=H\) by submodularity. Hence \(d_U\le(w-1)(H-m-\Delta)\), or
\[
 hm\ge(c-w+1)(H-m)+\nu+\sigma+(w-1)\Delta .
\]
This is a conditional improvement, not a complete H3 proof.
