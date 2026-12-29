# Generic concavity, ceiling-to-floor slack, and exact grouped-basis marks

**Status:** mathematical lemmas with proofs, independently reviewed at the level below. Not yet Lean-checked. They apply to all orders; no assumption that H3 is done.

Let D=1+∑(d_i−1), N=∏d_i, J_r the rank-r sum-of-pure-tensors Jacobian, A_r=max rank(J_r), A_0=0. For any finitely many subsets of a sufficiently long tuple of pure factors there is a single common nonempty Zariski open set on which all their tangent-spans are maximal: each separate rank condition is an open minor condition pulled back under a surjective coordinate projection from an irreducible product of affine factor spaces; select a nonzero minor for each and multiply.

## 1. Concavity
Fix r≥1, take r+1 owners simultaneously generic for every subset used. Let U be tangent span of owners 1…r; V that of 2…r+1. Then rank U=rank V=A_r, rank(U+V)=A_{r+1}, and rank(U∩V)≥A_{r−1} since it contains the common owners' span. By the dimension formula for U+V and U∩V,
A_{r+1}+A_{r−1}≤2A_r.
Hence Δ_r=A_r−A_{r−1} is nonincreasing. Also 0≤Δ_r≤D because adding one owner adds ≤D dimensions.

## 2. Floor transfer by small ceiling slack
Let R=ceil(N/D) and suppose A_R=N has already been established for the SAME FORMAT. Set g=RD−N≥0. Losses ℓ_i=D−Δ_i are nonnegative nondecreasing integers summing to g for i≤R. If A_p<pD for p≤R−1 then some ℓ_i≥1 for i≤p, so ℓ_p≥1 and g≥R−p+1. Thus A_p=pD for every integer 0≤p≤R−g (in nonperfect cases p≤R−1). In particular g=0 or g=1 implies all lower ranks nondefective, and ceil fills all larger ranks. When g≥2 this lemma alone does not prove floor, and a conditional or unverified H3 ceiling cannot be consumed as an unconditional proof. This is a route to reuse *actual* Friedland results without rebuilding lower-rank geometry.

## 3. Exact rank inside the basis-mark configuration family
Write W for all but the last factor, M=dim W, L=dim Segre Y; last factor C has dim c. Given integer t_j≥0 with Σ_j t_j=r, put t_j pure owners in C mark e_j; let τ(t) be maximal affine tangent-span rank of t generic pure points in W, τ(0)=0. Let S=span of all r pure W owners. In each slice j, the parent tangent sum equals S+ sum of T_i in group j. Its maximal dimension for the fixed assignment is min(M,r−t_j+τ(t_j)). Upper bound: the local group tangents have rank at most τ(t_j) and contain their own pure points, and at most r−t_j pure directions are added. To attain it fix a local group achieving τ(t_j) (empty group means span zero), then choose the other pure vectors with independent images in its quotient until saturation. The pure cone spans W. Each slice's maximality is nonempty open on the common product of ALL owner factors; simultaneous intersection attains every slice maximum. Hence exact maximal parent Jacobian rank **among this assignment family** is
Σ_j min(M,r−t_j+τ(t_j)).
This is a certified lower bound, not generally equality, for unrestricted generic rank.

τ(t) is concave by §1. Thus for fixed r, g(t)=min(M,r−t+τ(t)) is discretely concave (increments of r−t+τ(t) nonincreasing; clipping at a constant preserves discrete concavity by the piecewise-linear concave interpolation). Replacing any pair t_i≥t_j+2 by t_i−1,t_j+1 cannot decrease the sum. Repeating reduces Σ_j t_j² and terminates at a balanced count t_j∈{⌊r/c⌋,⌈r/c⌉}. Hence an optimum over all basis-assignment counts is the balanced count rank formula, not a claim arbitrary marks are no better.

Sufficient subabundant condition: τ(⌈r/c⌉)=(L+1)⌈r/c⌉ and r+L⌈r/c⌉≤M imply the formula gives r(c+L). (All lower τ's expected by deleting owners.) Sufficient superabundant condition: for every present balanced count t, r−t+τ(t)≥M. If Y has at least three nontrivial factors then τ(2)=2(L+1): the two coordinate pure tensors differing in every nontrivial factor have disjoint radius-one support because Hamming distance≥3. Thus for k≥4, all d_i≥2, c<r≤2c and r+2L≤M, the parent is nondefective. This is a uniformly proved region; likely overlaps existing known regions and must not be claimed novel without comparison.

## 4. Single-axis auxiliary fibers
For the AOP mixed state with s full owners and u additional fibers in last axis only, each fiber is p_probe⊗C and no other aux arms. Replace S by span of s+u pure W products in §3. For s≤c the exact generic affine rank is
s min(M,L+s+u)+(c−s)min(M,s+u).
For s≥c and s+u≥M−L, choose the first c independent last-factor marks and all W products generic; S+T_owner=W, so full. Same proof of simultaneous shared parameters, no extrapolation to other-axis arms.

Sources/provenance: standard AOP tangent-space and open-minor argument (AOP math/0607191), the six 2026-12-29 research lanes independently reached variants of these statements. This file is a reusable Lean-oriented self-contained proof; next obligation is to handle non-basis marks and true shared quotient geometry. No claim of full AOP.
