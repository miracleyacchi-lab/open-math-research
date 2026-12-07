# Independent review of the existing all-even square closure

2026-12-07 JST. This review is limited to the existing all-even argument and the exact finite-reduction arithmetic. It is not an independent reproof of every archived research document, a new original-Jacobian certificate suite, a Lean kernel check, an official submission, or a claim of literature priority.

## Conclusion

I found no mathematical gap in the targeted dependency chain for the paper/computer-assisted statement

\[
\operatorname{Spans}\!\left(a,m,\left\lceil\frac{am^2}{a+2m-2}\right\rceil\right)
\quad\text{for every even }a\ge4,\ m\ge a.
\]

Here Spans means surjectivity of the literal three-arm tangent map at actual rank-one factors over C. The standard nonzero-minor/product-grid argument supplies the precise fixed `Fin(2am^2+1)` factors required by the assigned parent. This closure does not need the proposed PR169348 split, and its current proof does not need generic-corank divisibility.

The statement remains a paper/computer-assisted result. Its nontrivial geometric dependencies, finite certificate reflection, and connection to the actual assigned Lean predicate are not all kernel checked. The original assigned parent, which also includes odd first dimensions, remains separate.

## Scope and exact dependencies inspected

The principal integrated source was `/workspace/scratch/9c352440dddf/continuation_closure_audit/PROOF.md`. I read and reconstructed the following pieces from that source, its pinned dependency copies, and the independent audits included alongside it:

| Dependency | Key hypothesis I checked | Finding |
|---|---|---|
| Universal even width-two border | a=2s, m>=a, r>=s(m-s+1); actual old/new factors | Divided-difference interpolation kills the reserved coordinates, then paired first-factor supports kill the remaining coordinates. The common-open gluing is legitimate. |
| Short-head whole-plateau theorem | d>=4, 1<=K<=floor(d/2), one targeted scalar per ordinary block | Generic prescribed kernels are constructed on genuine Segre zero pairs. Ordinary blocks have independent actual variables. |
| Segre-section lemma | ell<=2d-3, marked diagonal base locus | Base cotangent maps have full rank; generic smoothness and Koszul connectedness justify irreducibility. Both projections need only linearly span, not dominate. |
| Pooled extra block | 2Kq<=Q, residual R<2K, subset budgets | Any two scalar core images span the core output. For at least three components one may target one by a collision and use two others for the core; whole-subset rank opens coexist. |
| Asymmetric arbitrary-core GUC | Exact baseline A_j=Q-eF-2e*w_j; capacity 2(e+l)<=d | A zero-owner active block contributes 2eB scalar evaluations. Replacing this with the balanced baseline would be wrong, but the audited theorem and checker use the correct baseline. |
| Multiple-owner local core | z owned generic marked products; other common products generic | The rank M(z), scalar projection ranks J(z), and local max-of-four-cuts formula follow from explicit coordinate witnesses and generic rank-one evaluations. |
| Disjoint components | e=0, one core label per component, at most one positive member per block | Joint component minors are actually realizable using disjoint block variables. Separate pair ranks alone would not suffice. The e=0 restriction is essential. |
| Threshold s>=43 | Three exhaustive correction regimes, actual quota caps unchanged | The refinement alters only integer demand choices and keeps the geometric hypotheses. No divisibility rounding is needed once disjoint components close the parity residual. |

The source collection is identified by the following previously recorded Git blobs:

- Universal border: `8a13ad2749218954d25d2368d71983664490c57e`.
- Short-head construction: `8605c6645a94de1502ae405d96b07fd251752e2e`.
- Segre sections: `30ef92fecf2cd97eb6eca811d30ef2594cf51bf9`.
- Uniform quota band: `e0dcb111786ec276ae6d090006c1ff9133ed0344`.
- Asymmetric bridge: `441e19036c0e8e9aaf81373faa04018be879c618`.
- Disjoint-component transfer: `777db9b002c1699bb7a6da7c90e9f330f6058ab2`.
- Multiple-owner core: `dbe7e775d24f0f69eb5ba8d54841023d9f6cf643`.

These blobs identify the earlier source versions cited by the local audit documents; the accompanying source manifest hashes the exact local files inspected here.

## Why the geometric genericity argument is valid in this limited setting

A statement that each pair separately has enough rank would not prove a global result if their rows remain coupled. The existing even closure avoids that inference in three distinct ways.

1. In the ordinary short-head construction, one block targets one scalar. Its desired kernel is actually prescribed via independent rank-one pairs on an irreducible zero variety. Kernels in distinct ordinary blocks are therefore independently available. Linear Hall-Rado is then applied to genuinely prescribable kernels.
2. In the arbitrary-core GUC, the single-parameter ownership limit separates the final system by first-factor pairs. For each entire pair block, the required actual rational minor is nonzero on the same unrestricted parameter space. The product of these whole-pair nonzero minors remains nonzero. This does not assert that a coupled shared-core map has arbitrary independent residual planes.
3. In the shared-label component construction, e=0 removes the hidden pure compatibility rows from zero-owner pairs. Within one component, each head block has only one positive member, so the entire component can be witnessed jointly. Only then are whole-component opens intersected.

The order of limit and specialization is also material. The rational leading minor is formed over unrestricted actual parameters first. A convenient target specialization shows it is nonzero. One subsequently intersects its open with all other strip determinant opens, and lifts the collision parameters to nonzero values. One is not claiming an original-Jacobian certificate at a singular limiting specialization.

## New independent exact arithmetic verification

`independent_anchors.py` was written without importing the previous certificate producer or checker. It checks the rank formula directly and compares two independent descriptions of every parity anchor: direct rank-drop detection and exact ceiling-quotient interval jumps.

For a=2s, d=s-1, let

\[
N=sd^2,\qquad K(m)=\lceil N/(m+d)\rceil,
\qquad r(m)=s(m-d)+K(m).
\]

At fixed parity, a width requires a seed precisely when it is the first width, or K drops from the previous width. Otherwise the universal border proves it from the width two smaller. The tested cutoff is the proved continuous tail

\[
T(d)=2d^2+d-4\quad(d\text{ even}),\qquad
T(d)=2d^2+d-2\quad(d\text{ odd}).
\]

Fresh results:

| Range | Widths below the tail | Exact anchors | Propagated widths |
|---|---:|---:|---:|
| 5<=s<=42 | 46,569 | 9,308 | 37,261 |
| 5<=s<=99 | 631,749 | 90,343 | 541,406 |

The counts agree with the existing closure record. This run verifies only the arithmetic coverage and canonical seed list; it does not rerun the 88,405 GUC certificates or the literal finite-field matrices. The integrated audit already supplies those distinct checks, which must retain their own provenance.

The small-axis lists were also independently recomputed:

- a=4: (m,r)=(4,7),(5,9).
- a=6: (6,14),(7,17),(10,25),(11,28).
- a=8: (8,24),(9,27),(10,31),(15,50),(16,54),(33,121),(34,125).

The a=6 result is extra: this axis is excluded from the original assigned parent.

## Useful exact simplification: enumerate only the quotient intervals

If K=ceil(N/n)>1, its exact integer plateau is

\[
\left\lceil\frac NK\right\rceil\le n\le
\left\lfloor\frac{N-1}{K-1}\right\rfloor.
\]

For a fixed width parity, adjust the right endpoint down to the current parity and jump directly to the next denominator two larger. When K=1, the parity has reached its infinite stable tail. This generates exactly the required parity anchors, including skipped correction values, without checking every intervening width.

The script uses this fact to give an independent coverage checker. It also yields a modest general complexity improvement: there are only O(sqrt(N))=O(s^(3/2)) distinct quotient values, hence O(a^(3/2)) parity seeds for each even first dimension. To see the bound, split denominators at sqrt(N): there are at most sqrt(N) small denominators, and all larger denominators have at most ceil(sqrt(N)) possible ceiling values. This is a simplification of the finite-reduction bookkeeping, not a new solution of an odd-axis case or the original conjecture.

## Archive inventory and routes that must not be recycled as proofs

The deduplicated 2026-12-03 index contains 1,103 canonical entries: 66 Lean entries, 27 references, 991 research entries, and 19 submission entries. These are indexed files, including logs and helpers, not 1,103 independent theorems. The later live ledger and local audit records add further work. I inspected the broad historical index and ledger headings/failure entries, but did not independently reprove every archived source.

The older records explicitly limit or refute several proposed routes:

- A finite numerical family or a sparse lattice of dimensions does not settle arbitrary dimensions.
- A bound for a special collision or coordinate model is not a generic tensor-rank obstruction.
- Weighted transportation feasibility was disproved in all six orientations for an explicit infinite perfect family; retrying the same universal feasibility claim does not solve the original problem.
- The one-owner independent even-credit menu has a real parity obstruction. The disjoint-component transfer removes this particular obstruction; the menu cannot simply be declared sufficient by optimizing harder.
- In a coupled shared-core problem, separately generic pair ranks do not justify independently general residual spaces. The actual joint-minor condition must be proved.
- The disjoint-component proof cannot be reused unchanged when e>0: zero-owner members then retain pure compatibility rows sharing the same block variables.
- Multiple pure points in a singleton first-factor summand, or three points confined to a literal 3x2x2 product subspace, can create a forced dimension loss in that construction. Non-affine tails and their exact curvature relations must be retained in odd-axis work.
- A successful auxiliary arithmetic Lean workflow does not certify the geometric constructions, all archived files, or the exact upstream target.

## Recommended continuation

The even sector does not require another broad parameter scan unless a concrete geometric dependency is challenged. The productive remaining work is the actual odd-axis coupled map, with all shared factors and curvature terms retained, and the formal bridge for the completed geometric results. The original assigned parent must be reported open until those genuinely missing cases are proved.
