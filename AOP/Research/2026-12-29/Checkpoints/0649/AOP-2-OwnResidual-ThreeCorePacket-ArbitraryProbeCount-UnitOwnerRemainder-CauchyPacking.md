# Own residual 3-core packet: exact arbitrary probe count with unit owner remainder, physical Cauchy packing

30 December 2026 JST. PAPER theorem, no Lean. This genuinely merges the previous opposite-sign small packets when h=3 or5 and q=2. It remains an isolated supported packet theorem, not a full own schedule or arbitrary mixed-global claim.

Use the exact three-core packet setup from AOP-2-OwnResidual-ThreeCoreOffDiagonalPolynomialChain-ExactEqualGap-And-MixedBoundaryTarget.md and the one-probe Loewner pole source. Namely h selected own last columns all have the same t prior killed A directions, a−t=m+2; total original own labels p=mk+ρ≥k; remaining residual e=k−ρ−m≥0. The outside original radial labels are used per the exact reduction (k−h virtual labels, (m−1)(k−1) whole-row constraints, r'=ρ+m−1 radials on e3⊗W). For integers q,n≥1 with

    h=qn+1,     h≤e+1≤k,     h≤k,

the expected rank min(qk,h e) of q additional actual AC radial probes supported on this h-column packet is attained generically. No parity or equal-gap assumption. If q≥h, separate one-column probes give full rank trivially; prior proof q=1 includes h=1. The new theorem allows genuinely mixed q>1 and actual unit owner remainder.

## 1. Exact equations

Choose physical own and virtual A factors x_i=(γ_i,γ_i t_i,1) in 3-core, with γ_i=1/g_i nonzero and t_i distinct; virtual and selected B labels b_i. The normalization of cross normal at e3 and constraints from W give residual B_{ij}=a_j(v_i), i≤h, j≤k, where Q=W^⊥ basis matrix has rows a_j∈(C^(e+1))*, rank e+1, and v_i∈ker a_i (diag zero). Choose selected rows a_i=e_i^*, i≤h, so variables V_{i,l}=v_i(l) satisfy V_ii=0, all other h e coordinates free.

Take all q genuine probe A factors e2, with independently free C weights given by a q×h matrix U on selected own last columns. The actual output at middle coordinate j is the q-vector

    U diag_i( (g_i−g_j)/(t_j−t_i) ) (a_j(v_i))_(i≤h),

with self-term i=j omitted (zero from diagonal). Selected rows j≤h have hard-coded a_j=e_j^*, and distinct t_i,g_i nonzero. Virtual outside rows j>h may choose a_j, t_j, g_j freely, independently of each other and from U (t_j distinct and g_j nonzero). Repeated g_j are allowed. Q full rank/open addressed below. These formulae are the exact true cross normal ratios, not independent matrix entries.

## 2. Generic U common Cauchy-stack rank

For a selected subset I of qn=h−1 owner indices, and n distinct virtual evaluation nodes s_j away from their t_i, the stacked qn×qn matrix with row blocks

    U[:,I] diag_i(1/(s_j−t_i)), j=1,...,n,

is generically invertible in U (and nodes). To see each required determinant is not identically zero, partition I into q disjoint n-subsets and choose row a of U supported on its assigned n-subset with entries 1. Each resulting block is a square ordinary Cauchy matrix invertible at distinct nodes (multiply row/column rational relation by common denominator, polynomial degree bound and evaluate at poles). Fixed nonzero factors on owner columns preserve rank. Hence each such rank condition holds on a nonempty open in U for ANY fixed legal nodes. Finitely many of these determinants, and generic full-spark U (any q-column submatrix invertible), can be imposed simultaneously in the SAME freely chosen U. For any prefix selecting fewer than n row blocks, row independence follows from the full-rank matrix. This is used repeatedly below, including one evaluation node equal to a selected t_l when l∉I.

## 3. Selected coordinates completeness

For each coordinate l≤h, variables V_{i,l} have i≠l, count h−1=qn. Selected physical output j=l already gives q equations on these variables, with diagonal factors (g_i−g_l)/(t_l−t_i) (all nonzero). Choose n−1 further actual virtual rows with a_j=e_l^*, g_j=g_l, and t_j distinct from all prior and selected nodes. They supply n−1 additional q-row blocks on exactly those same variables, and with the initial selected node t_l have the full rank of §2 (fixed nonzero g_i−g_l factors). So all selected coordinate variables are killed. Even if only a prefix of those rows used, all original qh selected rows and each used virtual block are independent because coordinate l blocks disjoint and their stacked ranks full. Each selected coordinate takes n−1 new virtual rows.

## 4. Unselected coordinates, exact one-variable carry

For each coordinate l>h (up to e+1), there are h=qn+1 variables. Choose one owner i_l. Use n actual virtual rows with a_j=e_l^*, g_j=g_(i_l), t_j distinct. Owner i_l coefficient is exactly zero (actual equal g choice), and every other owner its fixed nonzero column factor times Cauchy entry. §2 gives full rank qn=h−1 on the other variables, leaving precisely the single scalar V_(i_l,l). Therefore all these stages contribute q independent equations per virtual row.

Choose i_l in the periodic order 1,2,...,h repeated, so every consecutive group of at most q of these remaining coordinate labels has distinct chosen owners (q<h). Group their leftover scalars in such batches. For each batch L of coordinate indices, add a SINGLE genuine virtual row with

    a_j = Σ_{l∈L} e_l^*,
    g_j nonzero and distinct from all selected g_i,
    t_j distinct from all used nodes.

On the true residual after the preceding coordinate rows, a_j(v_i) is zero unless i is one of the distinct owners i_l in this batch, in which case it equals exactly V_(i_l,l). Hence the q equations from this row restricted to those leftover scalars have coefficient matrix equal to the corresponding columns of U scaled by their nonzero Loewner factors. Generic full-spark U makes them independent (rank |L|≤q); for a full batch q they give exactly q independent rows. No carry between unrelated generic model blocks; these scalars are actual residual variables under literal previous constraints. Different batch variables disjoint.

## 5. Count, row and column cases, and actual rank-open completion

Let E0=e+1−h≥0 count unselected coordinate indices. All selected output rows (h rows, q equations each) are included initially. Number of additional virtual row nodes needed to kill entire packet equals

    h(n−1) + E0 n + ceil(E0/q)
      = ceil(h e/q)−h,

using h=qn+1. The sequence is ordered as: selected-coordinate completions, then unselected-coordinate completions, then leftover scalar batches. Every new virtual row adds q independent scalar equations until the possible final partial batch, which saturates. Every prefix before saturation has this independence, with the initial qh selected output equations independent by §3. Thus if only k−h actual virtual labels are available, take the corresponding prefix when fewer than this count, or extend with arbitrary rows when more. Exactly min(qk,h e) rank is obtained on the coefficient variable space V_ii=0.

When a row-sign prefix uses only some coordinate directions, its special Q matrix (rows a_i and a_j) need not yet have full column rank e+1. This is not a silent degeneracy claim: the maximal coordinate-matrix determinant just exhibited is a nonzero polynomial minor in the free virtual a_j variables, with selected rows fixed e_i^*. On that same parameter space Q-full-column-rank is a nonempty polynomial open because k≥e+1 and selected h rows independent (complete using virtual rows); all virtual a_j nonzero is also an open. Intersect these opens with the exact nonzero determinant to obtain a true physical full-rank Q witness. Then ker a_i coordinates describe unique B rows, and W=ann Q supplies the required r' actual outside e3 radial labels. t,g and U retain their actual values and nonzero denominators; virtual g may repeat but remain nonzero, t distinct. Thus coefficient-matrix rank is a true mixed tangent correction rank for the literal packet.

## 6. Scope and next residual

For central e/k and adjacent own packet sizes n0=floor(k/e), n0+1, their union h=2n0+1 with q=2 satisfies h=qn+1, provided h≤e+1 (automatic for sufficiently large central widths). So this proves the expected rank of the MERGED actual two-packet support regardless of which combined sign. In particular h=3,q=2 for k/e∈(1,2), h=5,q=2 for k/e∈(2,3). More generally h=qn+1 handles arbitrary q, beyond isolated one-probe and equal-gap packets.

It does NOT yield h=qn+r for arbitrary r>1. Nor does it prove every own column has equal previous t advances, or that global partition into these admissible packets shares one sign. The remaining mixed owner remainders/previous-advance counts and full own+ext actual joint rank are separate. Do not claim full local or global AOP from this packet theorem.
