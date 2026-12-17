# Exceptional columns in the cotangent test for full marked records

**M.** This is a sufficient record-dominance lemma. It works with *unmarked* radial products at column coordinates, leaving the marked second factors general. The exceptional columns are coupled only after the other projections have been killed. It is not an assertion that local ranks in arbitrary target spaces add.

The differential setup is that of first-gap-and-widthfree-third/MARKED.md §§1–2 in Friedland/Workstreams/RECT-H3/2026-12-16 at 1660eff1a996e3ec08a68beabc19a621409667b0. We allow either orientation of the two axes, since the full-domain definition and the group of changes fixing the crosses are symmetric under their interchange. Use $\mathbf C$.

Let $X,Y$ have dimensions $A,B$, and $k<\min(A,B)$. Put $X_0=\langle e_i:1\le i\le k\rangle$. The marked products are $e_i\otimes y_i$ for independent general $y_i\in Y$ spanning $Y_0$. The raw joint domain is
$$
 \widetilde{\mathcal D}=X_0\otimes Y+X\otimes Y_0.
$$
Its quotient by the marked products is $\mathcal D$; the $i$th tangent domain is denoted $\mathcal D_i$. In the script all indices start at zero. We shall show dominance with the $k$ marks held fixed. Varying the $y_i$ below only supplies a common nonempty open on which we can fix their values. A basis change in $Y$ normalizes them, so this gives precisely the record definition of MARKED.

## 1. Linear equations before and after killing the marks

Choose $1\le q_j\le A$, $1\le j\le B$, with $\sum q_j=E+k$. Write $f_j$ for the coordinate basis of $Y$. Take the $AB-E-k$ unmarked products
$$
       x_\nu\otimes f_{j(\nu)},\qquad
       \#\{\nu:j(\nu)=j\}=A-q_j,
$$
with independent first vectors within each column. Quotienting by them gives a map
$$
 \widetilde\Phi:X\otimes Y\longrightarrow U=\bigoplus_j U_j,\qquad
 \widetilde\Phi(x\otimes f_j)=F_jx\in U_j,\qquad \dim U_j=q_j ,
$$
where $F_j$ is any surjection with the prescribed kernel. Assume
$$
                      \sum_j\min(q_j,k)\ge k^2 .                       \tag{1}
$$
Then $\widetilde\Phi$ is generically injective on $C=X_0\otimes Y_0$. In fact choose $y_i$ with any $k$ coordinate evaluations independent on $Y_0$. Give each $j$ a successive segment of length $\min(q_j,k)$ in one periodic word on the $k$ first indices; use those coordinate functionals as rows of $F_j$ and complete to full row rank. Every index receives at least $k$ distinct column evaluations, so all $k$ rows of a kernel vector in $C$ vanish. This is an open rank test. In particular the marked images are independent. Denote the further quotient by them by $V$ and its composite map by $\Phi$.

Consider a cotangent annihilator as in MARKED §2 for the genuine quotient, varying all unmarked products in the full space, the quotient frame and the allowed private-domain changes. By the frame variation lift it to $\widetilde{\mathcal D}$ as a combination of all kernel products with coefficients in $V^*$. Delete its marked terms, obtaining
$$
 T'=\sum_\nu x_\nu\otimes f_{j(\nu)}\otimes\beta_\nu
                      \in\widetilde{\mathcal D}\otimes V^* .
$$
This does not affect any private coordinate. Regard $V^*$ as a subspace of $U^*$ annihilating the marked images, and write $\beta_{\nu,j}$ for the $j$th component. The product variations imply
$$
     \beta_{\nu,j(\nu)}=0,\qquad
     \beta_{\nu,j}F_jx_\nu=0\quad (j\ne j(\nu)).                       \tag{2}
$$
Indeed the first variations use $X\otimes f_{j(\nu)}$, the other ones $x_\nu\otimes f_j$. Also $\widetilde\Phi T'=0$ since its product terms are from the unmarked kernel. If $T'=0$ the original cotangent in $\mathcal D$ is zero, which suffices.

## 2. A separate test on an ordinary target column

Fix $l$ and write $b_\nu=\beta_{\nu,l}$. Omit sources with $j(\nu)=l$ by (2). Write $K$ for a basis of $Y_0^\perp\subset Y^*$, and fix $u_i\in Y^*$ with $u_i(y_h)=\delta_{ih}$. For every row index $w$ and form $v$ set
$$
                  G(w,v)=\sum_\nu x_{\nu w}v(f_{j(\nu)}) b_\nu .
$$
The following necessary conditions involve *only* $b_\nu$ in this one target:
$$
\begin{array}{rlrl}
 b_\nu F_l x_\nu&=0,\\
 G(w,v)&=0 & w>k,\ v\in K,\\
 G(i,v) F_l e_i&=0 & i\le k,\ v\in K,\\
 G(w,u_i) F_l e_i&=0 & w>k,\ i\le k .
\end{array}                                                         \tag{3}
$$
The vector equations come from membership in $\widetilde{\mathcal D}$. The next scalar tests vary the private marked-row coordinates toward $e_i\otimes f_l$. Finally the coefficient of $e_w\otimes y_i$ in a tail row is $G(w,u_i)$ in output $l$, independent of the chosen extension of $u_i$ by the vector equations. This is also a private coordinate of $\mathcal D_i$; it may likewise be varied toward $e_i\otimes f_l$. These variations preserve all shared cells. Tensor coefficients are read after pulling back to $U$, so testing one column is legitimate even though the marked images have been divided out.

In **col** in lower34.mjs eliminate the vector constraints with the nullspace $J$ of their coefficient matrix (one row per $(w,v)$, one column per remaining source). Full row rank is checked. Writing the list of covectors as $J^{\mathsf T}Z$ when the kernel basis is stored as rows, the three scalar families give the implemented matrix on $Z$. Full column rank forces all $b_\nu=0$. Any one target of each ordinary height suffices, because permutations of columns with equal owner counts preserve the parameter family. For each test only the target quotient frame is needed; the right-inverse chart uses the first $k$ columns of the matrix of the $y_i$.

## 3. The remaining targets need not satisfy (3)

Call the first $m$ target columns exceptional. Suppose (3) kills all ordinary components. If $m=0$, this concludes the proof. Otherwise put $U_*=\bigoplus_{j\le m}U_j$ and let $\Phi_*$ project $\widetilde\Phi$ onto $U_*$. Now $T'$ is supported on $U_*^*$. Fix a complement of $Y_0$ by the last $B-k$ coordinate vectors (an open choice in the indicated chart). In addition to $C$, use the following private cells for mark $i$:
$$
 \mathcal P_i=\{e_w\otimes y_i:w>k\}
                  \ \cup\ \{e_i\otimes f_j:j>k\}.
$$
Together with a basis of $C$ these form a basis of $\widetilde{\mathcal D}$. The coefficient of each such private cell in $T'$ belongs to
$$
 P_i=\left(\Phi_*\left(
  \langle e_h\otimes y_h:1\le h\le k\rangle
                +X\otimes y_i+e_i\otimes Y\right)\right)^\perp
                        \subset U_*^* .                             \tag{4}
$$
This follows from the marked-image annihilation and *all* private variations toward $\mathcal D_i$. For $m=1$ already $\Phi_*(X\otimes y_i)=U_*$ generically by surjectivity and a nonzero coordinate, so every $P_i$ vanishes.

For $m\ge2$ let $\pi:U\to U/\widetilde\Phi(C)$. A sufficient additional test is independence of the following list, using a basis for each $P_i$:
$$
  \left\{\pi\widetilde\Phi(v)\otimes\lambda :
              i\le k,\quad v\in\mathcal P_i,\quad
              \lambda\in\text{the chosen basis of }P_i \right\}.      \tag{5}
$$
In fact $\widetilde\Phi T'=0$, and applying $\pi$ drops precisely the central terms of this expression, so (5) forces all private coefficients to vanish. Then $T'$ is supported in $C$, and its vanishing follows by (1). This is a simultaneous residual test, not separate rank guesses on the exceptional outputs.

In **hot**, general full-rank $F_j$ are sampled directly: each arises by taking a basis of its kernel as the owner list. Here $N$ consists of rows annihilating the images of the $k^2$ basis cells of $C$; their independence is checked. It represents $\pi$. The code uses the actual annihilator (4), then tests (5). To see why the test is open even if these annihilator dimensions vary, regard the unrestricted private coefficients in $U_*^*$ as unknowns, impose (4) as linear equations and simultaneously impose their vanishing sum in (5). The combined system has trivial kernel exactly when the reduced test passes; this is an open full-column-rank condition on the fixed-rank chart for $C$.

## 4. Simultaneity

All tests above are nonempty opens once witnessed: full rank of (3) after vector elimination is equivalently full rank in the original system, and the preceding argument applies to (5). The actual parameter space of independent owners in each column, their quotient frames and the independent $y_i$ is irreducible (open sets in affine spaces and frame bundles). Thus the individual witnesses may use different specializations. Their joint open yields cotangent vanishing for one genuine quotient. All witnesses over the prime field lift through nonzero integer minors, or after clearing the displayed minor-chart denominators. In particular a possibly smaller nullspace after lifting a matrix is never presumed to have the same basis as its finite-field witness. Surjectivity of the differential implies dominance in characteristic zero. The incident-domain maps that are changed are exactly the private ones permitted in MARKED; there has been no variation of the selected products to manufacture extra differential rows.

For the published CROSS_COST §1 and CROSS_LIFTS companion geometric statements, use `fc29f194675232a073a87817aef5ecbf99bffc40`, all-first-axes-from-25/. The earlier MARKED_FAN/ATLAS/FANS sources are pinned in [DEPENDENCIES](DEPENDENCIES.md).
