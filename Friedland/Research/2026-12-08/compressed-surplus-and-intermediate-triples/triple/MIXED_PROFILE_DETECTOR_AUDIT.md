# Independent audit: one five-slice row and many three-slice rows

2026-12-08 JST. Mathematical audit by `literature_audit` of the root's compressed three-mode construction. Sections 1–4 verify the detector, marks, and parameter choices. Section 5 records the subsequent independent review of the constructive core input.

## Outcome

The mixed-profile determinant argument is valid. Identical scalar polynomials across every row are unnecessary. One five-slice row with polynomial `P3_n` and `gamma-1` three-slice rows with polynomial `P1_n` still give a nonzero detector for every lower ideal, after choosing one common positive scale for the five-slice block. The choice is compatible with fixed mixed marks, fixed unused support spaces, and the Borel argument.

## 1. Actual support count and E-variable elimination

Let gamma be positive and odd. Use one five-slice/four-mark three-mode scalar gadget, and gamma-1 disjoint three-slice/one-star-mark one-mode gadgets. The latter are now regarded as three-mode gadgets by adjoining the E variables at each first slice.

In each three-slice group the first covector is `(1,-1,0)`. Add an E mark with first vector `(1,1,0)` on its first two coordinates. Its four equations independently kill the two p(E) variables and the two q(E) variables, because the corresponding two head slopes and their squares are distinct. The third first coordinate has zero alpha value. Pair these third coordinates across the gamma-1 groups; gamma-1 is even. For each pair add one E mark supported on their sum. These marks kill all remaining E variables in the same way.

There are therefore

\[
a_0=5+3(\gamma-1)=3\gamma+2,
\]

\[
k_0=4+(\gamma-1)+\frac32(\gamma-1)
=\frac{5\gamma+3}{2},
\qquad 4k_0-3a_0=\gamma.
\]

Each new E mark annihilates every component alpha covector. Its long factors are both E, so it has no star variable and no detector inhomogeneity. For the reserved test tensors, both general core-tail corrections vanish because their long covectors annihilate E and star. Thus the surviving scalar rows are literally the old one-row scalar gadgets, not independently assigned abstract rows.

The E elimination does not require the complete first-factor marked list to be independent. That independence fails in the compressed range and must not be invoked. Its replacement is the separate central-core theorem.

## 2. Mixed-profile determinant

Set the three-slice scales to

\[
\rho_g=6^g,\qquad g=0,\ldots,\gamma-2,
\]

and let R be the five-slice scale, initially an indeterminate. Fix the component annihilating covectors `alpha^(g)`, one on each disjoint active group. For each eventual allowed R define

\[
\alpha_i(R)=\sum_{g=0}^{\gamma-2}\rho_g^{\gamma i}\alpha^{(g)}
+R^{\gamma i}\alpha^{(*)},\qquad 0\le i<\gamma.
\]

The adaptive Ferrers construction for a size-gamma ideal gives, for each cell c, an offset `d_c` in `[0,gamma-1]`, an exponent `n_c=s+d_c`, a nonzero coefficient `c_c`, and distinct integer weights `w_c=gamma*i_c+d_c`. Its actual detector entries are

\[
M_{g,c}=\rho_g^s c_c P^{(1)}_{n_c}\rho_g^{w_c}
\quad(g<\gamma-1),
\]

\[
M_{*,c}=R^s c_c P^{(3)}_{n_c}R^{w_c}.
\]

The scalar polynomials are those already proved nonzero: `P1_n=49-304*2^n` and the positive five-slice polynomial `P3_n`. Here all exponents are at least four.

Remove the nonzero ordinary-row factors and the column factors `c_c P1_(n_c)`. After also factoring `R^s` from the last row, the remaining determinant is

\[
f_I(R)=\sum_{c\in I}(-1)^{\operatorname{pos}(c)+\gamma}
\frac{P^{(3)}_{n_c}}{P^{(1)}_{n_c}}
V_{I\setminus\{c\}}R^{w_c},
\]

where each cofactor V is the determinant of the `(gamma-1)` by `(gamma-1)` matrix with entries `6^(g*w)`. It is an ordinary Vandermonde determinant in distinct numbers `6^w` and is nonzero. Every coefficient of the displayed polynomial is therefore nonzero, and all powers `w_c` are distinct. Consequently `f_I` is not the zero polynomial. This is a coefficient argument, not an asymptotic assertion about cancellation.

For gamma=1 the empty Vandermonde cofactor is one; the same conclusion holds directly.

## 3. One scale and one group action for all ideals

There are finitely many lower ideals of size gamma. Their nonzero polynomials have finitely many roots. Node collisions and equality with one of the ordinary scales add only finitely many excluded positive values. Choose a positive integer R outside this finite set. It works simultaneously for every ideal.

For this R the coefficient matrix defining the named alpha covectors is an ordinary Vandermonde matrix in the distinct positive numbers

\[
\rho_0^\gamma,\ldots,\rho_{\gamma-2}^\gamma,R^\gamma.
\]

Thus the named alpha basis spans exactly the fixed span of the component covectors. In particular

\[
A_0=\bigcap_i\ker\alpha_i(R)
=\bigcap_g\ker\alpha^{(g)}
\]

is independent of R. All actual displayed mixed first factors lie in this space for every R. The long support spaces and covector bases are unchanged.

Choose R once and then freeze the named alpha basis, the lower-ideal list, the support spaces and the corresponding triangular group. The detector specializations may still vary their pure-tail powers with the ideal, as in the prior adaptive proof. For each ideal freeze its actual pure block. Its nonzero augmented minor is then a nonzero polynomial in the same restricted mixed marks. Their finite common open intersects any separately proved nonempty exact-core open. There is no circular choice of a basis after selecting a fixed point.

## 4. Padding and remaining dependency

Appending four-slice/three-mark square homogeneous groups preserves the surplus and leaves all component alpha covectors zero on the new coordinates. Choose their distinct positive nodes to avoid the already fixed active nodes. Their invertible homogeneous blocks have no detector right side. Thus the determinant argument extends to every admissible padding with `a=3gamma+2+4v`.

The separate core theorem must verify the exact conormal dimension on this fixed restricted mark space, allowing dependent first-factor marks. Once that input is established, the existing arbitrary-gamma Borel proof, simultaneous stack construction and unrestricted cross-head open intersection apply without change.

## 5. Independent review of the dependent-first core input

I subsequently read the complete files
`../core/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md`,
`../core/COMPRESSED_NU3_SCALAR_COPY_PROOF.md`, and the copied exact pair theorem
`../core/sources/EXACT_PAIR_RECTANGULAR.md`.
Their constructive core argument passes the following independent check.

For support dimensions `(p,b,b)` and complementary dimensions `(gamma,gamma,gamma)`, expanding the three tangent arms gives four distinct tensor sectors. Their dimensions add as

\[
\dim T=\dim T_0+\gamma\operatorname{rank}(YZ)
+\gamma\operatorname{rank}(XZ)+\gamma\operatorname{rank}(XY).
\]

Every pair-product rank is at most k. Thus a central tangent sum of dimension
`k(p+2b-2)` and three independent pair-product lists imply the claimed full core dimension exactly. The sector calculation does not require independent individual first vectors.

In the central space, split the even dimension p into pairs and distribute the k own points with counts `floor(2k/p)` and `ceil(2k/p)`. Put
`T=max(2,ceil(2k/p))`. Under

\[
T\le b,\qquad b^2-k\ge T(b-1),
\]

all positive parts in the copied exact pair formula are untruncated, including the separate t=0 and t=1 cases. Each local conormal is consequently
`2b^2-2k-2t(b-1)`. Their sum is
`pb^2-k(p+2b-2)`, the central parameter-count lower bound. The local maximal minors coexist on the actual allocated-factor parameter space; this proves a nonempty central rank open in the full support space. The same gate implies `k<=b^2` and `k<=pb/2`, so the three pair-product rank opens are nonempty and meet that central rank open. This proves the required full-core open on precisely the fixed support space used in Section 3.

For the compressed counts
`a=2s+1`, `h=s+1`, `k=(3a+gamma)/4`, `p=a-gamma`, `b=h-gamma`,
the displayed base identity

\[
b^2-k-3(b-1)=(\gamma^2-10\gamma-3)/4
\quad\text{at }a=3\gamma+2
\]

is correct. It is nonnegative for every odd gamma at least eleven. Increasing a by four raises its left side by `4b-5>0`. The separate small starts `(gamma,a)=(1,9),(3,15),(5,21),(7,27),(9,33)` satisfy the exact gate and the interpolation-degree condition as recorded in the companion proof. The congruence `a congruent gamma mod4` makes the padding count integral.

The common-mark perturbation is therefore justified by a proved nonempty core open, rather than by the former independent-first-factor condition. Once this open is intersected with the finitely many actual detector opens, the inherited Borel and cross-head argument applies in the same way as in the earlier arbitrary-surplus proof.

**Audit status:** the mixed-profile determinant, scalar E elimination, finite common scale, constant first support, fixed-basis order of choices, padding, constructive dependent-first core theorem, and their common-open compatibility pass this independent mathematical review. The final critical-ceiling and opposite-parity arithmetic is a separate review. This is a paper-level audit, not a Lean-kernel result or a claim that the original parent has been closed.
