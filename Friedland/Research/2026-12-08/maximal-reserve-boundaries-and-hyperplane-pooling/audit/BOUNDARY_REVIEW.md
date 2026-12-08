# Independent review of the all-odd maximal-reserve detector and square boundary

2026-12-08. Reviewed mathematical sources:

- `../boundary/ALL_ODD_BOUNDARY_DETECTORS.md`, SHA256
  `bd3e5bc61cb1ec9699fc7f07a565bc5a79661fe4d4f2ba4e64c676f6bc499d2c`.
- `../root/NEAR_QUADRATIC_BOUNDARY_AND_BANDS.md`, SHA256
  `c8aaceddf50d2cb3bb0e60ab92f6a4bed9c6cf138f18cffff6bdbac0a134a092`.
- `../boundary/BOREL_WITH_EXTRA_RESIDUAL_ROWS.md`, SHA256
  `d4810b194cabb25eb16fa13d60f696717e95df7093740a79cfb571fdb4902018`,
  subsequently read in full and checked against Section 5 below.

**Review conclusion:** the detector and the displayed global arithmetic are
mathematically consistent. The generalized Borel argument needed when
`gamma>=rho` is given explicitly below. These are proofs of the stated
near-quadratic ranges, not of all lower widths or of the entire assigned parent.

## 1. Exact overflow and the chosen nodes

Write `a=2s+1`, `rho=s-1`, `j=s mod4`, `k=(3s+j)/4` and
`gamma=4k-a=rho+j`. The values satisfy all integrality and dimension gates.
In particular `5gamma<=3a` reduces to `5j<=s+8`, valid for all `s>=4`;
the smallest tight case is `s=7,j=3`.

The polynomial `q_a(T)=T^a+T-1` has no zero root. A common root with its
derivative would satisfy `T=a/(a-1)>0`, incompatible with
`aT^(a-1)+1=0`. Also `q_a(T)+q_a(-T)=-2`, so no pair of roots has equal
squares. Thus all literal radial denominators required by the head model
are nonzero, without requiring real or positive roots.

The signs of the elementary symmetric coefficients are correct:
`E_(a-1)=E_a=1`, with all intermediate `E_r=0`. Using the exact pinned
other-node division formulas, not their low-degree formal substitute, gives

\[
A=1+\mathbf1_{s\text{ odd}}T^{a-1},
\qquad
B=\begin{cases}T^a-1,&s\text{ even},\\-1,&s\text{ odd}.
\end{cases}
\]

At a node, `B+TA=0`. After the shared `T^-3` normalization, the last two
responses are therefore exactly

\[
(c-\mathbf1_{s\text{ odd}})T^{a-4}-T^{-3},\qquad c'T^{a-3}.
\]

The entire response space F has dimension `rho`. Multiplication by `T^3`
gives monomials of degrees `s+3,...,a-2`, one polynomial
`dT^(a-1)-1`, and `1-T`. Their linear independence follows first from the
linear term, then the constant term, then the distinct monomial degrees.
This remains valid when `d=0`.

The same argument with the additional degrees `3,s+1` proves
`F intersect span(1,T^(s-2))=0`. The four exponents
`0,1,s-2,s-1` are distinct for `s>=4`, proving `U_2 intersect D U_2=0`.
Evaluation of every polynomial used here is injective because its degree
is strictly less than `a`.

## 2. The projective rank-stratum count

Take `ell=dim U` in `{1,2}`, `X` an ordered k-tuple of rows in `U^perp`,
and unknown `(v,P)` with `P in F`. Set `w=v+P`. The relevant quotient
vectors are `D^3v,D^4v,w,D^2w` modulo U. If their rank is r, each row
of X imposes r independent linear equations, so the k rows impose kr.

The projective dimension bounds were checked as follows.

| r | Bound for projective unknown stratum | Reason |
|---:|---:|---|
| 4 | `a+rho-1` | Entire projective unknown space |
| 2 or 3 | `rho+ell+6` | Relation in P^3; P has rho parameters, lambda in U has ell; a nonzero degree-at-most-four diagonal polynomial has at most four zero entries; subtract one for scaling nonzero unknowns |
| 1 | `2ell+3` | Each of `(D^3v,D^4v)` and `(w,D^2w)` has a P^1 relation, an ell-dimensional U term and a kernel of dimension at most one; then projectivize the pair |
| 0 | empty | `D^-3 U intersect D^-4 U=0` forces v=0; `F intersect U=0` then forces P=0 |

For rank one, distinct squares are essential to the statement that
`C+ET^2` vanishes on at most one node. For ranks two and three, the relation
polynomial cannot be identically zero: its four monomials have distinct
degrees and the relation lies in P^3. The projectivization subtraction is
legitimate because the incidence equations are homogeneous in `(v,P,lambda)`
and the unknown is nonzero.

For all odd `a>=33`, the inequalities
`rho+8<2k` and `7<k` hold. The rank-four inequality is automatic from
`4k=a+gamma>=a+rho`. Each bad incidence therefore has dimension strictly
less than the X parameter space. A generic X yields full column rank
`a+rho`. Its first a columns are the homogeneous strip map; the remaining
rho columns are independent in its quotient.

This also forces `rank X=k`: otherwise the four block rows have total rank
at most `4(k-1)=a+rho+j-4<a+rho`. Hence a reserve completion in `ker X`
can be made with the required rank.

## 3. All lower ideals are accounted for

When the last-two-index projection J has size rho, every first index is
zero and the preceding F is the complete response space. When `|J|=rho-1`,
lower closure forces the unique extra first-index cell to lie over the
origin. Taking `alpha_1=T^(s-2)` makes its actual origin response
`T^s alpha_1=T^(a-3)`, exactly the otherwise missing last response column.
One common X annihilates both first covectors. No individual-image
surjectivity is being substituted for their joint independence.

For `|J|<=rho-2=s-3`, the pinned hierarchical construction needs only
`s>=|J|+3`, since the highest actual response degree is determined by J.
Its scale weights still distinguish all cells by their first index.
The available gamma output rows may be reduced to any required total
rho by taking at most one or three rows in each ordinary group.
`5gamma<=3a` also ensures the first-mark kernel has dimension at least
gamma, hence at least rho, so the reserve-rank open intersects the
detector open.

The pure C-axis tail-list exception is correctly repaired by using one
Y power `s+2` and C powers `3,...,s+1`; its product degrees are still
`s+3,...,2s+1`. Its smallest coefficient is positive, including at the
power-three endpoint. No third overflow appears.

The two general core-tail correction terms vanish for these reserved
tensors because both long covectors annihilate the actual star marks.
This is a genuine specialization of the original equations; it is not a
deletion of terms from an unrestricted core calculation.

## 4. Finite base certificates and characteristic-zero lifting

All twelve odd dimensions `9<=a<=31` are covered by 398 exact modular
certificates. The coefficient range `1,...,ceil(s/2)` contains every
positive coefficient from the permitted tail assignments. The first
rho-2 columns are normalized nonzero monomials; only the displayed last
one or two columns depend on the coefficient choices.

The modular X entries must be interpreted via the stated rational lift:
keep the randomly chosen entries as integers and solve the last one or
two coordinates rationally so that X annihilates the chosen covectors.
The corresponding denominator, as well as node and radial denominators,
is invertible modulo 1000003. The exact integer-node symmetric
coefficients reduce to those used by the script. A nonzero minor modulo
the prime is therefore a nonzero rational minor in characteristic zero.
Simply using all stored modular residues as rational entries without
this reconstruction would not suffice; the proof correctly specifies
the reconstruction.

This reviewer independently drove a complete replay of all 398 records:
deterministic seed, attempted rows, selected pivot rows, determinant and
factor/matrix SHA256 all matched. The replay reused the author's modular
construction functions; it is not claimed as a second literal-equation
implementation. Code and result are `replay_boundary_certificates.py`
and `BOUNDARY_REPLAY.json`.

Pinned certificate SHA256:
`1f04895135e4d4e4e0ded90d706b8b62a6d3f88162054e7b37eed1b409742c1e`.
Pinned source script SHA256:
`5309fa668767f0dd059a10e8415d91a79346b87bc417448a6f81f34ce96997fd`.

## 5. Why Borel stacking still works with gamma>=rho

Fix a common good mixed tuple and its core conormal K. Let each factor's
reserve be a rho-dimensional dual space, annihilating the corresponding
mixed support. Use the connected solvable group G generated by triangular
changes inside each reserve and shears from the complementary dual space
into that reserve. Its contragredient primal action fixes all mixed
factors pointwise, so K is stable.

Use the full admissible actual head family, with arbitrary pure first
bases and tail coordinates. This family is G-stable; the special node
and monomial choices were only witnesses of nonempty determinant opens.
Define the bad locus in `Gr(rho,K)` to consist of the rho-planes on which
**every** admissible head with injective homogeneous map has residual
rank less than rho. It is closed: for each fixed admissible head this
is a determinantal closed condition, and the intersection of these
closed conditions is closed. It is G-stable by covariance of the actual
equations. Its residual target may have dimension gamma; only its
rho-by-rho rank condition matters.

If the bad locus were nonempty, the projective Borel fixed-point theorem
would supply a G-fixed rho-plane. Such a plane lies in the tensor product
of the three reserves. Indeed, if one of its vectors has a component
outside a reserve in any factor, rank-one shears into each of that
reserve's rho independent directions produce rho independent vectors in
the plane. The original vector is independent of them, contradicting
dimension rho. Repeat for each factor.

The independent reserve tori then make the fixed plane a span of tensor
coordinate weight vectors; triangular invariance makes its rho cells a
product-chain lower ideal. The common-tuple detector theorem excludes
every such ideal. Hence the bad locus is empty.

For a residual subspace S of dimension at least rho, choose any rho-plane
in S; an injective detector on it gives rank at least rho on S. For
dimension less than rho, extend S to a rho-plane in K and use its
injective detector. Here K has dimension at least rho. Thus every S
admits rank `min(rho,dim S)`, and q successive blocks leave conormal
at most `[dim K-rho*q]_+`.

No step requires the residual target dimension to equal rho, only
`gamma>=rho`. This proves the extension needed by the root manuscript.
The independently nonzero original cross-head reconstruction minors can
then be intersected with the successful head minors in the full
irreducible actual-factor parameter space, as in the pinned argument.

## 6. Exact core and critical count

With both long mixed factors on star lines, and k independent first
factors, the full core tangent span has dimension `a+2rho*k`: its first
arms fill `A tensor star tensor star`; the other two arms have dimension
`rho*k` each in disjoint sectors. Therefore

\[
K=as^2-a-2\rho k
 =\rho\{a(s+1)-2k\}=\rho q_0,
\]

where `m_0=a^2+1-j` and `q_0=(m_0-s)/2`. The smaller reserve is essential
when `j>0`; this is not the previously excluded equal-gamma reserve.

For `r_0=aq_0+k`, the original critical slack is exactly

\[
\sigma_0=r_0(a+2m_0-2)-am_0^2=a(k-1)+j q_0.
\]

It is nonnegative. The stated expression for
`Delta_0=(a+2m_0-2)-sigma_0` is positive for all `a>=9` and the four
allowed residues. Thus `r_0=R_a(m_0)`. The surplus pays precisely for
the defective star-line core and the loss of j available rows per block;
neither is omitted.

At `m=m_0+2ell`, the same construction has
`sigma=sigma_0+gamma*ell`, while the denominator grows by `4ell`.
It stays critical exactly while `(gamma-4)*ell<Delta_0`. For the inherited
width-one extension, the budget gap is positive because `q>=q_0>s^2`,
and its target has critical condition
`(gamma-2)*ell<Delta'_0`. The explicit sign of `Delta'_0` is positive
exactly in residue classes `j=0,1`, as claimed.

For `a=9`, the new same-parity result covers all even `m>=82`; the
width-one bridge covers odd widths through 215. At odd `m>=217`, the
pinned nu3 family has `h=5,gamma=1,k=7,p=8,b=4,T=2,Z=106`.
Its degree and pair-core gates hold and `(m-5)/2>=106`; its critical
surplus is one. Thus the asserted complete tail `m>=82` follows.

These conclusions preserve the original fixed-factor-before-target
quantifiers using a nonzero original Jacobian minor of degree at most
`2am^2`. They prove exact complex generic rank only on the stated ranges.
They do not bound every tensor's rank by that generic value and do not
close the entire square parent or provide a geometric Lean kernel proof.

## 7. Historical overlap correction

The root manuscript's final version correctly labels its `a=9,m>=82`
tail as an alternate proof. The pinned prior project files explicitly
state all-width results for `a=9,11,13`; their theorem statements and
anchor-reduction explanations were read here. Their original Git blobs are
`d88afc9b9bd874afc99f518b2fe2c6d2718a5962`,
`354a68f3a765028a3a778e8095db0d75b9b85018`, and
`b3e7dae1f6ecf0d66eb04d8ba2634d346ce26745`, respectively.
Their historical finite-certificate suites were not replayed by this
reviewer. The new uniform detector includes these first dimensions, but
their boundary cases must not be counted as added project coverage.
Incremental square-range comparisons should concentrate on the remaining
odd first dimensions at least 15 and retain all stronger prior results.
