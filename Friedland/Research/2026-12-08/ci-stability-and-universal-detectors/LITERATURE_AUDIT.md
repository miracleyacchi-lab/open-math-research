# Primary-source comparison and the exact ceiling-fiber target

Checked 2026-12-08 JST against research commit
`1096ebd664365e0c77b14f076aded0253c16a6c5`.
This is a targeted independent recheck of the current proof's dependencies
and relevant public work, not an assertion that every paper, private result,
or historical artifact has been independently reproved. The latest project
proof bundle, its `OPEN_TASKS.md`, the actual paired-nu3 reduction, and
`root/JET_MULTIGRADED_COMPOSITION.md` were read directly. Earlier detailed
comparisons are retained in their original paths and are not copied again.

## 1. Target and known overlap

The original source is Friedland, *On the generic and typical ranks of
3-tensors*, arXiv:0805.3777v5, Conjecture 5.1. For
`3 <= a <= b <= c <= (a-1)(b-1)`, excluding `(3,2p+1,2p+1)`, it asks for
complex generic rank `ceil(abc/(a+b+c-2))`. Its Jacobian/tangent discussion
and Section 5 distinguish this from maximum rank and real typical rank.
The square target therefore has

\[
N=am^2,\qquad D=a+2m-2,\qquad r=\lceil N/D\rceil.
\]

The project's current assigned parent additionally retains its exact
inherited exclusions and requires fixed bounded integral factor arrays
before `forall T`. A generic-rank statement alone does not silently replace
that formal interface; the original nonzero tangent minor and finite-grid
argument still supply the bridge.

Friedland's known-value list and the Abo--Ottaviani--Peterson (AOP) results
already include the four-slice square family and equal-sided cubes. Thus
the actual tight A4 receiver-jet controls and the newly shortened cube
formal proof are mechanisms or formal coverage, not new unresolved formats.

Primary source: <https://arxiv.org/html/0805.3777v5>, Sections 3--5.

## 2. What AOP induction provides

In AOP, *Induction for secant varieties of Segre varieties*, Definition 3.2,
`T(n;s;a)` asserts the actual expected dimension of full and partial tangent
spaces. Theorem 3.5 requires both smaller partial-tangent statements to be
**true and superabundant**. It concludes the corresponding larger statement
by an exact-sequence argument. Superabundant dimension counts alone do not
satisfy the two hypotheses. Example 3.19 explicitly records a failed
reduction involving `T(2,2,2;3;0,1,1)` before changing the splitting.

For the current paired nu3 family, homogeneous injectivity of the receiver
and a sufficient total number of rows do not prove that every actual
high-projection input is detected. For the attainable-kernel approach,
separate groupwise full ranks do not establish joint injectivity on the
same factors. Both are precisely actual-rank obligations that AOP's theorem
requires as inputs. It remains a valid assembly tool after those inputs
are proved.

Primary source: <https://arxiv.org/html/math/0607191v3>, Definition 3.2,
Theorems 3.4--3.5, Example 3.19.

## 3. Quantitative nondefectivity does not reach this exact ceiling

Blomenhofer--Casarotti, *Nondefectivity of invariant secant varieties*,
Theorems 1.1 and 4.8, gives for the ordinary Segre cone the generic-rank
upper bound

\[
\operatorname{grank}(a,m,m)\le N/D+D,
\]

and nondefectivity below `N/D-D`. Here the affine rank-one cone has dimension
`D`; it is not the ambient dimension `N`. The gap is additive in `D` and
is positive in our admissible formats. Consequently the theorem does not
give `grank = ceil(N/D)`, either in the missing smaller widths or in the
opposite parity of the project's sharper tail. It can serve as an external
upper bound, not as a replacement for a critical-point-count construction.

Primary source: <https://arxiv.org/html/2312.12335v2>, Theorems 1.1, 4.8.

The original-author survey Bruzda--Friedland--Zyczkowski,
*Rank of a tensor and quantum entanglement*, arXiv:1912.06854v4,
Conjecture 4.12 and Section 4.5, still formulates the conjecture and records
finite numerical checks through dimensions at most 20. Those checks do
not prove a formula for arbitrary dimensions.
Source: <https://arxiv.org/html/1912.06854v4>.

## 4. A precise alternative from concise secants, including the ceiling surplus

Jagiełła--Jelisiejew, *Unrestrictions and concise secant varieties*,
arXiv:2604.24879v3 (19 September 2026), Section 1.5.2, presents the general
Segre nondefectivity problem as open and suggests studying one degenerate
fiber of the proper concise-secant map. Theorem 4.21 identifies its tame
open with an abstract secant space. Section 4.5 explicitly restricts its
generic-finiteness formulation to the subcritical setting; the concise
space has the nonembedded expected dimension.

**Applicability correction derived here.** At the exact ceiling, set

\[
\sigma=rD-N,\qquad 0\le\sigma<D.
\]

For an irreducible proper parameter variety `X` of dimension `rD-1`, whose
image under `f : X -> P^(N-1)` is the `r`-th secant variety, the appropriate
test is one **nonempty fiber of dimension at most sigma**. Indeed, writing
`Y=f(X)`, fiber dimension gives

\[
\dim X-\dim Y\le\dim f^{-1}(y)\le\sigma.
\]

It follows that `dim Y >= rD-1-sigma = N-1`; since `Y` is closed in
`P^(N-1)`, its image is the whole ambient projective space. Together with
the parameter-count lower bound this yields the expected generic rank.
This elementary criterion applies whenever the stipulated irreducibility,
dimension and proper-image hypotheses have been established for the chosen
parameter space; it does not assume that a suitable fiber has been found.

If `sigma>0`, every nonempty fiber has dimension at least `sigma`, because
`dim Y <= N-1`. Thus a finite-fiber search is impossible in that case.
For `sigma=0`, a finite nonempty fiber suffices. This corrects the target of
any attempted import of the subcritical finite-fiber proposal to the
critical ceiling. It supplies no new square-format witness by itself.

Primary source: <https://arxiv.org/html/2604.24879v3>, Sections 1.5.2, 4.4,
4.5; the displayed ceiling-fiber deduction is our explicit reasoning,
not a theorem attributed to that paper.

## 5. Current public formal work

Direct GitHub PR API reads on 2026-12-08 returned the following. A further
updated-order query for `0805.3777`, limited to 30 results, found no newer
relevant entry than the already recorded cube shortening. That is the
query's bounded observation, not a claim about all ongoing work.

| PR | Current state | Exact head SHA | Relevance |
|---|---|---|---|
| [169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) | Open, unmerged | `8d17c3c15051e77a943e28d1aa026e2736fbb73d` | Our seven-slice split remains unaccepted; its children are not thereby proved. |
| [187667](https://github.com/lefttosolve2/open-math-agents/pull/187667) | Open, unmerged | `c5e03989d2d73d59a0880b75150c46e96bfee6ad` | Three-slice gap-two candidate; different formats. |
| [187396](https://github.com/lefttosolve2/open-math-agents/pull/187396) | Open, unmerged | `a93634a343445c3cb9a96bd782f33de27fb281c4` | Three-slice sparse-conic candidate; different hypotheses. |
| [190253](https://github.com/lefttosolve2/open-math-agents/pull/190253) | Open, unmerged | `926c74c7da2cd53fa2fbabe4a30f75e8050f03d1` | Remaining three-slice finite cases; not arbitrary square widths. |
| [200324](https://github.com/lefttosolve2/open-math-agents/pull/200324) | Open, unmerged | `e9fc256c0b8eeb162e7bf26a9da19217edc5bc13` | Local augmented tangent candidate; not a general joint-rank theorem. |
| [219231](https://github.com/lefttosolve2/open-math-agents/pull/219231) | Merged | `5168a9d9e5bd90c17170a7c35d8c30dcff7a9dd8` | Four-slice squares, already-known mathematical family. |
| [220977](https://github.com/lefttosolve2/open-math-agents/pull/220977) | Merged | `69bd51ffdf7a333bfd0b303c5cff7a9aea6fbd82` | Actual paired marking under its specific critical equality and specimen hypotheses. |
| [221490](https://github.com/lefttosolve2/open-math-agents/pull/221490) | Merged | `317c30c3b9eef2a2966ea0ca3e4fec80a9f2cadc` | Shorter cube proof; no new general square-width coverage. |

The mathematical scope descriptions are checked against the directly read
PR bodies and the exact source analyses already retained in the latest
bundle's `baseline/external/EXTERNAL_PROGRESS_COMPARISON.md` and
`external/EXTERNAL_DELTA_COMPARISON.md`. This continuation does not relabel
those earlier full-source analyses as new compilation or reexecution.

The accepted simultaneous-surjectivity lemmas from PR186099 remain useful
only after each required rank-open has an actual nonzero specimen. Their
finite product construction cannot establish an unproved individual
determinant or a moving-subspace universal statement. No formal source or
unaccepted proof is silently added to the active Lean dependency graph.

## 6. Consequence for the next proof step

None of these inspected external statements closes the remaining odd square
widths. This continuation now supplies the actual uniform high-projection
paired-nu3 input theorem for a>=257 and 9gamma<=5a-128, including the
reserved ideals and special stripes. Its incidence argument and the exact
both-parity tail with leading coefficient 9/10 were independently reviewed
in `INDEPENDENT_MATHEMATICAL_AUDIT.md`, Sections 9--10. These are project
paper proofs with explicit inherited dependencies; they are not presented
as consequences already established by the external sources or as new
geometric Lean verification.

The sharper inherited one-parity tail and its specified opposite-parity
bands retain their separate coverage. Widths below the combined known
tails for unbounded odd a remain open. A common arc with a nonzero joint
regularized receiver minor is still a possible route for those widths.
The exact expected-fiber criterion above is another formulation, whose
required all-dimensional fiber construction has not been supplied.
