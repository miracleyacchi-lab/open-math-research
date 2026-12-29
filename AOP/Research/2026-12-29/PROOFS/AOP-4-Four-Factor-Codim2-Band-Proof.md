# Four-factor near-unbalanced band, second quotient layer

Status: mathematical proof using the preceding codimension-one band and 64+3 explicit modular linear-algebra checks; not Lean-checked, no priority claim. Includes arbitrary tails, not just finitely many tested formats. Let $a,b,c\ge2$ with at least one dimension $\ge3$. Put $N=abc$, $S=a+b+c-3$, $R=N-S-1$, $R_2=R-1$, and $g=\lceil (S+2)/2\rceil$.

**Theorem.** Every secant of the four-factor Segre with vector dimensions $(a,b,c,d)$ has expected dimension whenever
$$R_2-\lfloor R_2/g\rfloor\le d\le R.$$

The whole band is sorted at the last factor and contains no AOP exception. Indeed with $M=\max(a,b,c)\ge3$ one has $R_2=abc-a-b-c+1\ge3M-3$ by minimizing the other two dimensions at 2, and $g\ge3$. Thus the lower bound is at least $2R_2/3\ge2M-2>M$. The upper bound $R=N-S-1$ is below $N-S+1$, hence balanced, and since the two largest dimensions differ it excludes $(2,2,n,n)$. For the all-binary first three dims the earlier codimension-one result applies as stated there; this extension does not claim the exceptional four-all-binary case.

## 1. The exact critical-rank reduction

Use notation $U,W,P,Q,U_i$ and the tangent quotient from the companion first-layer proof. The required finite generic assertions here are:

- At $r=R_2$, $\dim Q=S+2$ and every $U_i$ has dimension $S$, and for any $g$ of the $R_2$ marks their $U_i$ intersect trivially. Sections 2–4 prove the last assertion; generic maximal rank follows from the same spanning-pure-vector argument as in the companion.
- At $r=R$, $\dim Q=S+1$ and every $U_i$ is a hyperplane whose normals on any $S+1$ marks are independent, by the earlier proof. By extending smaller subsets to $S+1$, their normals are independent for all smaller subsets as well.

Let $d$ be below the first-layer band; otherwise the theorem already follows from that band. Put $k=R_2-d\ge0$. The lower-bound hypothesis on $d$ gives $k\le\lfloor R_2/g\rfloor$. For $k>0$, divide $R_2$ marks into $k$ groups of sizes at least $g$ and choose last-factor spaces of dimensions one less than the group sizes and a sole full-support circuit inside each. For $k=0$, take independent last directions. At $r=R_2$ the quotient map is injective by the trivial group intersections (the same coordinate-by-coordinate circuit calculation). The room is
$$Nd-R_2(d+S)=2R_2-(S+2)k\ge0,$$
because $kg\le R_2$ and $2g\ge S+2$.

At $r=R=R_2+1$ put $\ell=R-d=k+1$. Our $d$ is below the first-layer band, so $\ell>\lfloor R/(S+1)\rfloor$ and in particular $R\le\ell(S+1)$. Also
$$\ell\le1+\lfloor (R-1)/g\rfloor\le\lfloor R/2\rfloor,$$
using $g\ge3$ and $R\ge7$. So divide the $R$ marks into $\ell$ groups each with size $2\le n\le S+1$, possible by distributing $R-2\ell$ extra marks within total capacity $\ell(S-1)$. Take one full-support circuit per group as above. The kernel in each group has dimension $S+1-n$ by conormal independence. Consequently its quotient image has dimension $nS-(S+1-n)=(n-1)(S+1)$, all of the corresponding quotient summand. Thus $r=R$ fills. Its superabundant room is $R(d+S)-Nd=\ell(S+1)-R\ge0$. These two ranks cover the critical ranks (equality on either side permitted). All lower and higher secants follow as in the companion.

## 2. Second-layer conormal form

By permuting the first three axes assume an available tail coordinate $T$ in the first axis. Starting from the two-star set of the companion, retain also the single coordinate formed by the $T$ index in that axis, index 1 in the second axis, and index 0 in the third. This coordinate is at Hamming distance two from each star center, hence genuinely additional. There are $2(S+1)+1$ retained coordinates; take pure coordinate marks on every omitted coordinate. The retained pure map is
$$F(v,x)=\big(p(v),(x_e,x_e s_{i(e)}(v))_e\big),\qquad
p(v)=((1,A)\otimes(1,B)\otimes(1,C),T,TBC,TB),\quad v=(A,B,C,T),\quad
(s_A,s_B,s_C)=(BC,AC,AB).$$
Here the $S-4$ remaining tails still have type A/B/C. Choose five core marks with tails zero, plus one mark per remaining tail $e$ with base $v_e$ and $x_e=1$, all others zero. There are $S+1$ seeds and altogether $N-(2(S+1)+1)+(S+1)=R_2$ marks. The five independent core vectors and distinct tail slots make the seed images independent. Write $V$ for the 6-dimensional annihilator in the dual of the 11 core coordinates of the five core marks. As before conormal coordinates on the quotient are $(\lambda,(\rho_e))$ with $\lambda\in V$. Their evaluation on $F$ is
$$L(F)=\lambda(p(v))+\sum_e x_e[-\lambda(p(v_e))+\rho_e(s_{i(e)}(v)-s_{i(e)}(v_e))].$$
At a core mark, the four derivative evaluations of $\lambda$ vanish, and all $\rho_e$ are determined by the tail derivatives with nonzero denominators. At tail mark $f$, the conditions are
$$\lambda(p(v_f))=0,\quad d(\lambda\circ p)(v_f)+\rho_f ds_{i(f)}(v_f)=0,\quad
\rho_e=\frac{\lambda(p(v_e))}{s_{i(e)}(v_f)-s_{i(e)}(v_e)} \quad(e\ne f).$$
Where $ds_{i(f)}\ne0$, the core component annihilates $p(v_f)$ and the three differentiated core directions tangent to the scalar fiber. If these four constraints on $V$ are independent, the full conormal is 2-dimensional and a basis of core components, together with the corresponding $\rho_f$, can be chosen on a regular pivot chart depending only on $v_f$ and the five core marks.

As in the companion, it suffices to show that the conormals of a specified subset of $g$ seeds have dimension 2 each and span all $Q^*$ at some specialization. This is equivalent to trivial common tangent intersection and an open condition with independent $R_2$ marks. Permutation and irreducibility then give one nonempty open for every subset and allow intersection with the generic maximal-rank conditions for all marks. No claim of maximal tangent ranks for the omitted-coordinate marks at this specialization is needed.

## 3. Sixty-four exact residue starts

Fix the five core tuples $(A,B,C,T)$:
~~~
191 122 15 199
104 145 87 15
243 23 26 175
140 38 174 120
243 101 212 13
~~~
For each type retain initially its number of tails modulo four, taking the first 0, 1, 2 or 3 rows of the corresponding list:
~~~
A: (122,23,99,49), (187,38,189,218), (119,220,58,151)
B: (202,18,163,202), (70,67,247,153), (76,71,90,107)
C: (54,199,38,111), (52,88,131,222), (97,30,227,243)
~~~
The checker orders marks core first and then tails by type. For $u$ retained tails, choose the first $g_0=\lceil(6+u)/2\rceil$ of these marks as the selected conormals. It checks span independence of the $5+u$ seed vectors in dimension $11+2u$. For each selected mark, the nullspace of the $5+u$ seed rows plus $4+u$ chart derivative rows has dimension 2. The checker concatenates their nullspace bases and checks rank $6+u$ by selecting the lexicographic pivot columns and then independent rows. The 64 residues of this last minor, in code order $n_A+4n_B+16n_C$, are:
~~~
177 182  97 202 155  49 248 224 206 203 170 161 133 243 104   7
153  68  37   9 175 171 223 175  54 169 239 106 142  48   1 117
 98 139 209 243  61  59 193  75 211 240 224 179  68 245  45   7
172 226 173  92 140 206  98  21 222  81 207 224  13 173  91 172
~~~
All computation is over $\mathbf F_{251}$. The checker also verifies that every required scalar denominator in this start is nonzero. The maximal row ranks in the defining seed and tangent matrices lift to characteristic zero using the same modular pivot minors. On the rational pivot charts the nullspace bases may be chosen to reduce to the finite-field bases (use the very same pivot columns); the displayed nonzero determinant implies a corresponding rational minor is nonzero. Thus this table is a proof of the needed conormal spans, not a numerical experiment.

## 4. Infinite addition in blocks of four

For any new block of four same-type tail marks choose two of its marks (indices 0 and 1) as selected marks, adding a total of four conormal rows. For its type $i$, take the $i$ coordinate, $T$, and one fixed other coordinate $u_h$ at mark $h$, and let the remaining coordinate be $(\sigma+\mu_h\varepsilon)/u_h$. Take $u_h,\sigma\ne0$ and distinct slopes $\mu_h$. Thus the four marks share scalar $s_i=\sigma$ when $\varepsilon=0$, and split with specified slopes. The conormal equations give simple pole coefficients at each selected row's off-own columns in its own block, with leading coefficient $\lambda(p(v_h))/(\mu_f-\mu_h)$ for source $f\in\{0,1\}$ and target $h\ne f$; its own leading coefficient is 0. To exhibit one parameter value with nonzero 4-by-4 leading block determinant, choose $\sigma=7$, slopes $(3,5,6,17)$, and $u_h=(2,3,5,7)$ for $h=0,1,2,3$. The literal choices of the type coordinate and $T$ are:
~~~
type A: A=(63,13,27,14), T=(32,209,118,211), (B,C)=(u_h,7/u_h)
type B: B=(100,216,24,199), T=(155,63,238,119), (A,C)=(u_h,7/u_h)
type C: C=(246,171,195,224), T=(203,172,145,80), (A,B)=(u_h,7/u_h)
~~~
At each selected mark the core covector constraints in the 11-dimensional core dual are the five $p(B_j)$ rows, the own $p(v_f)$ row, and three tangent rows: the type-variable derivative, the $T$ derivative, and $u\partial_u-v\partial_v$ in the two other variables. The last vector is tangent to $uv=\sigma$. Their modular nullity is 2 and lifting the same pivot minors gives regular rational basis charts near the specialization. The checker uses this basis, computes the displayed residues, and finds the 4-by-4 determinants $105,63,167$ mod 251 for types A,B,C. The coordinate quotient $7/u_h$ reduces modulo 251 in the checker, so these are valid rational witnesses. They prove nonvanishing of the residue determinant as a rational function of block parameters.

Choose all block parameters jointly in the opens just proved, and exclude all unintended equalities of scalars between blocks or between a block and the fixed residue start. Those exclusions are proper: a block's own scalar is its free parameter $\sigma$, and the other scalars are products of its free type coordinate with $u_h$ or $\sigma/u_h$. Each of the relevant values is thus a nonconstant rational function of that block independently of the external data. Internally all four marks have the same type, so all in-block equalities of the own scalar are intended and resolved by distinct slopes. The affine parameter space is irreducible, its desired open has a rational point, and the same $\varepsilon$ can be used for every block. Choose regular conormal bases within each selected block at its limit. The own coefficient is regular ($ds_i\ne0$), and no cross-block or base/singleton coefficient has a pole. Therefore the top Laurent coefficient of the full selected determinant is the product of the block determinants and the chosen square minor of the initial parity conormal matrix, up to sign and change of regular basis. To see this, all highest-order terms must choose a pole in each of the four rows of each block, and those poles use its four dedicated tail columns; the remaining rows/columns have exactly the old determinant in coordinates on $V$ and the retained singleton tails. The old square minor exists even with odd initial $6+u$; discard one initial conormal row as needed before adding blocks. Converting the base checker's ambient covectors to $(\lambda,\rho)$ coordinates is a linear isomorphism on the common quotient dual, so the chosen row indices are still independent. This Laurent coefficient is nonzero. Rational nonpole $\varepsilon$ away from the determinant root set yields all desired conormal spans. The chosen mark count remains $g$, as every block adds four dimensions to $Q$ and adds two selected marks.

Exact checker source: shared companion AOP-4-Codim2-Mod4-Pole-Checks.js (Node v24.24.0 executed successfully). It uses only exact small modular integer products, Gauss–Jordan elimination, nullspace basis extraction, and the triangular pivot certificate. There is no floating point rounding issue: all arithmetic operands involved in modular operations are integer <2^53. No unbounded enumeration or further H3 run is necessary for this theorem.
