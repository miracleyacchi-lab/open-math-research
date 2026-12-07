# Independent audit of the intermediate triple family

This is an independent reconstruction of the construction proposed by `proof_inventory`, requested by the parent after the compressed-surplus proof. The argument below establishes the stated exact local rank using actual factor supports and common nonempty opens. No numerical scan is used.

## 1. Precise local statement

Let `s>=1`, `b=2s+1`, `t=3s`, and `c>=3s`. In dimensions `3 x b x c`, take t full tangent points and E additional first-factor-only arms. The latter have the form `A tensor eta_e tensor zeta_e`, so each contributes at most three dimensions. Then their exact generic conormal dimension is

\[
\boxed{\bigl[3(s+1)(c-2s)-3E\bigr]_+.}
\tag{1}
\]

The proof constructs a sequence of actual external evaluations whose every prefix has rank `min(3E,3(s+1)(c-2s))`. It does not assert a corresponding formula for every intermediate overmarked triple format.

## 2. Own points and their exact conormal

Write `A=C^3` and decompose B into s coordinate pairs and one singleton:

\[
B=B_1\oplus\cdots\oplus B_s\oplus\langle w_0\rangle,
\qquad \dim B_j=2.
\]

For each j choose a basis `x_(j,1),x_(j,2),x_(j,3)` of A and three distinct scalars `lambda_(j,l)`. Let `T_j^t` be the operator on A with these eigenvectors and eigenvalues; let `T_j` denote its transpose action on A*. With a fixed basis `(u_j,v_j)` of B_j, put

\[
y_{j,l}=-\lambda_{j,l}u_j+v_j,
\qquad z_{j,l}=e_{j,l}\in C.
\]

The t marked C vectors are distinct coordinate vectors. Let

\[
P_j=\langle x_{j,l}\otimes y_{j,l}:1\le l\le3\rangle.
\]

The x basis shows `dim P_j=3`. Its annihilator in `(A tensor B_j)*` is exactly the three-dimensional graph

\[
L_j=\{(f,T_j f):f\in A^*\},
\tag{2}
\]

since `-lambda_(j,l) f(x_(j,l))+(T_j f)(x_(j,l))=0`.
The marked C arms impose that every C column lies in

\[
L=\bigoplus_{j=1}^s L_j\ \oplus\ A^*\otimes w_0^*.
\tag{3}
\]

For a marked column belonging to group g, the own A and B tangent arms impose these further constraints:

* Its component in L_g is zero. Indeed the A arm requires `(T_g-lambda_(g,l)I)f=0`, so f lies in the dual eigenline, and the B arm requires `f(x_(g,l))=0`, forcing f=0.
* In another pair j, its parameter f lies on
  \[
  \ell_{j;g,l}=\operatorname{Ann}\langle x_{g,l},T_j^t x_{g,l}\rangle\subset A^*.
  \tag{4}
  \]
* Its singleton component is the plane `x_(g,l)^perp` in A*.

On the open where the two vectors in (4) are independent, each foreign component is a line. Thus each marked column has dimension `(s-1)+2=s+1`. An unmarked column has dimension `3(s+1)` by (3). With `u=c-3s` unmarked columns, the exact own conormal dimension is

\[
D=3s(s+1)+3u(s+1)=3(s+1)(c-2s).
\tag{5}
\]

This is also the ordinary parameter-count lower bound
`3bc-t(b+c+1)`. Hence this specialization has the expected own tangent rank.

## 3. All required foreign lines can be independent simultaneously

For every ordered pair `(j,g)` with j!=g we need the three lines
`ell_(j;g,1),ell_(j;g,2),ell_(j;g,3)` to be independent in A*. This is a nonempty algebraic open in the same parameter space of all eigenbases and all distinct eigenvalues.

For an explicit witness for one ordered pair, take

\[
T_j^t=\operatorname{diag}(1,2,3),
\]

and choose the foreign group's x basis

\[
x_{g,1}=(1,1,0),\quad
x_{g,2}=(1,0,1),\quad
x_{g,3}=(0,1,1).
\]

This is an invertible basis. The three annihilator lines (4) are the three distinct coordinate covector lines, hence independent. Any three distinct eigenvalues may be assigned to this foreign basis to define `T_g`. All other groups remain free.

The full parameter space is a product of invertible-basis spaces and open sets of three distinct eigenvalues. It is irreducible. Each ordered-pair determinant is nonzero on it by the preceding witness; their finite product is nonzero. Therefore one actual set of own marks satisfies every required foreign-line condition simultaneously. It would be incorrect to assume independent choices of T_j for different targets, but that is not needed here.

## 4. Actual probes, including every prefix

The conormal splits by B summands and C columns as above. Every following probe is supported in one B summand and specified C columns; it therefore sees no other summand or column block.

### Foreign marked triples

For an ordered pair `(j,g)`, j!=g, take

\[
\eta=u_j,\qquad \zeta=e_{g,1}+e_{g,2}+e_{g,3}.
\]

Evaluation on graph (2) selects f, so the resulting vector equation is a sum of three scalar unknowns times the three independent lines (4). This single actual probe kills the entire three-dimensional tile. There are `s(s-1)` such tiles.

### Unmarked columns in each pair

For a particular unmarked column q and pair j, use `eta=u_j,zeta=e_q`. This evaluates `(f,T_j f)` as f and kills its three-dimensional graph component. There are `s u` such components.

### Three singleton planes

For a fixed own group g, its three marked singleton columns contain

\[
(f_1,f_2,f_3)\in x_{g,1}^{\perp}\oplus x_{g,2}^{\perp}\oplus x_{g,3}^{\perp},
\]

a six-dimensional space. Use two probes with `eta=w_0` and C coefficient rows

\[
(1,1,1),\qquad (d_1,d_2,d_3),
\tag{6}
\]

where the d values are pairwise distinct. The first probe has rank three because two distinct planes already span A*. The two probes jointly are injective: the two-by-three coefficient matrix has a one-dimensional kernel spanned by a vector `(c_1,c_2,c_3)` with every c_i nonzero. A triple of covectors in its kernel must have `f_i=c_i f` for one common f. The plane restrictions force

\[
f\in\bigcap_{i=1}^3x_{g,i}^{\perp}={0\},
\]

because the three x vectors form a basis. Thus the first probe removes three dimensions and the second removes the remaining three. Place these two probes consecutively in the sequence. There are s such six-dimensional tiles, using `2s` probes.

### Singleton unmarked columns

Each is a full copy of A*. Use one probe `eta=w_0,zeta=e_q` per unmarked column, for u further rank-three probes.

The total number of probes is

\[
s(s-1)+su+2s+u=(s+1)(c-2s)=D/3.
\]

Every prefix removes exactly three new dimensions per probe. Distinct tiles are supported in disjoint B/C coordinate sectors, and the only two-probe tile has the verified rank-three first prefix. For E beyond this list, the conormal is already zero and further arbitrary probes cause no problem.

The parameter-count bound is `dim K>=max(0,D-3E)` for all actual configurations. The constructed prefixes attain it. Nonzero-minor openness in the actual factor parameters gives the claimed generic equality (1).

## 5. The resulting perfect square-format family

Let s be odd with `s>=3`, and set

\[
a=2s+1,\qquad m=s(2s-1),\qquad r=sm.
\tag{7}
\]

The count is exactly critical and perfect:

\[
a+2m-2=(2s+1)(2s-1),\qquad
\frac{am^2}{a+2m-2}=s^2(2s-1)=r.
\]

Split one m-dimensional long axis into one three-dimensional summand and `(m-3)/2` pairs. Allocate `3s` full points to the triple and `2s` full points to every pair. Their total is
`3s+(m-3)s=sm=r`.

Each pair sees long dimensions `(b,c)=(2s+1,m)`, t=2s own full points and `E=r-2s` external first arms. The prior exact pair formula gives corank

\[
[2bm-t(b+m)-2E]_+
=[2m-4s^2+2s]_+=0.
\]

The triple sees t=3s, `E=r-3s`, and `m>=3s`. Formula (1) gives corank

\[
[3(s+1)(m-2s)-3s(m-3)]_+
=[3m-6s^2+3s]_+=0.
\]

All first arms split across the chosen first-factor summands; every own long arm stays in its assigned summand. Thus these are the actual groupwise conormals of the full tangent map, not an arbitrary residual model. For each group's witness all outside long factors are free and can realize the required external probes. Its nonzero maximal minor is a polynomial on the same irreducible product of all allocated actual factors. Their finite intersection supplies one simultaneous configuration. Hence the full tangent map spans at r.

The usual nonzero-minor product-grid argument gives fixed factors with entries in `Fin(2am^2+1)`, followed by arbitrary tangent-expansion variables, in the required order of quantifiers. The generic complex tensor rank is exactly r by the dimension lower bound.

For even s the width m is even and a pair-only split already gives the same perfect count; that is an older consequence of the exact pair theorem. For odd s the triple construction supplies the missing summand. Existing small-axis results and any published perfect-format overlap must still be separated from a priority claim.

## 6. Broad version with any number of singleton coordinates

The construction extends verbatim to

\[
b=2s+e,\quad e\ge0,\quad t=3s,\quad c\ge\max(b,3s).
\]

Use s graph pairs and e singleton B coordinates. Each marked column has `(s-1)+2e` dimensions; each unmarked column has `3(s+e)` dimensions. Hence the exact own conormal is

\[
D=3\bigl[s(c-2s-1)+e(c-s)\bigr]
=3bc-3s(b+c+1).
\tag{8}
\]

The pair blocks need `s(s-1)+s(c-3s)=s(c-2s-1)` probes. Each singleton coordinate independently needs `2s+(c-3s)=c-s` probes. Supports on distinct singleton coordinates are disjoint. The common eigenbasis/eigenvalue open is exactly the one already checked; no additional compatibility is needed. Thus every prefix still removes three dimensions, proving

\[
\boxed{\dim K(t,E)=[3bc-3s(b+c+1)-3E]_+}
\tag{9}
\]

for this whole family. At e=0,s=1,c=3 the initial conormal is already zero; the empty probe list handles that endpoint. In all cases the probe counts are nonnegative because `c>=3s`.

### General actual allocation corollary

Let a chosen first axis have dimension n>=2, and suppose integers s>=1,r=ns satisfy

\[
b\ge2s,\quad c\ge\max(b,3s),\quad
r(n+b+c-2)\ge nbc.
\tag{10}
\]

Split n into pairs if even, or one triple and pairs if odd. Give each d-dimensional group exactly ds own full points, for d=2 or3. All outside points give its actual first arms. The exact pair formula and (9) give local conormals

\[
\bigl[d\{bc-s(n+b+c-2)\}\bigr]_+=0.
\]

The common-factor open argument from Section 5 proves full span at r. This corollary does not require the final inequality in (10) to be an equality.

For square formats `(a,m,m)` with `a>=3,m>=a+1`, put
`r=ceil(am^2/(a+2m-2))`. If m divides r, set s=r/m and split the m axis. Then `2s<=a` and `3s<=m` automatically. To see the first inequality, if `2s>a`, then

\[
r-\frac{am^2}{a+2m-2}
>\frac m2\ge2,
\]

since the raw ratio is less than `am/2` and the next integer value of 2s is at least a+1. This contradicts the defining ceiling slack, which is less than one. For the second, `m>=a+1` gives the raw ratio at most `m^2/3`. If `3s>m`, integrality gives `s-m/3>=1/3`, so the gap is at least `m/3>1`, another contradiction. The remaining inequality in (10) is the ceiling inequality itself.

Consequently every such square format whose critical ceiling is divisible by m is covered by this exact construction. This is a sufficient divisibility class; it is not claimed to exhaust the remaining parent or to be absent from prior literature.

## 7. Audit conclusion

The proposed local theorem and its stated perfect-family application pass this independent mathematical reconstruction. The points requiring explicit treatment are: one common irreducible eigenbasis/eigenvalue parameter space for all foreign-line minors; the nonzero coordinates of the kernel of (6); rank three for its first prefix; disjoint support of all other probe tiles; and a common-factor open intersection in the final global allocation. All five points have been checked above.

This does not establish a universal intermediate overmarking formula: the exceptional examples recorded in `../triple/INTERMEDIATE_REDUCTION_AND_OBSTRUCTIONS.md` are outside this special construction and remain valid obstructions to such an extrapolation. Nor does this one infinite perfect family settle the original Friedland parent.
