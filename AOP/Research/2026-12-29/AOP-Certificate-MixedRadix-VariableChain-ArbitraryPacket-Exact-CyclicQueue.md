# Arbitrary packet rank for mixed-radix variable chains: exact cyclic queue

This theorem consumes the physical quotient in AOP-Certificate-MixedRadix-Cyclic-Graph-VariableChain-Physical-Quotient.md. The cyclic queue argument is the same elementary path-count mechanism as the geometry lane's AOP-2-Variable-TwoSlot-QueuePacket-PureKilledAxis-Exact-MaxRank.md §5; we explicitly give its generalized application and proof below. All labels here are actual physical pure labels. No pure old tangent seed or whole AOP claim is inferred.

## 1. Statement and exact private quotient

Let the core W of ambient dimension M have a selected doubled coordinate subproduct with q_0 half-words. Let 1≤B≤q_0−1, g≥1, n≥g, H=B g. The variable-chain construction gives R=(M−1)n−H independent pure W×A radial marks and quotient
    Q= ⊕_{ν=0}^{g−1} C[x]_{<A_ν+B},
where the chain lengths can be freely chosen with ∑A_ν=n. Choose balanced lengths A=floor(n/g) or A+1. Let g_1=n−A g, g_0=g−g_1. Thus g_0 chains have length A and g_1 have length A+1. They are ordered with short chains first. A≥1.

Let D_0 (the new physical factor, not the A operator in the quotient theorem) have dimension m≥1. For every integer α≥0 there is an actual choice of α pure W labels and actual D_0 vectors whose A-fibers in Q⊗D_0 have rank
    min(α n,m(n+H)).
The old graph weighted permutation may be chosen for these α,m, but R remains unchanged. This existence is a nonempty polynomial rank-open in the full actual old and new mark spaces.

For α≤m, use independent coordinate vectors in D_0 and nonzero pure endpoint E_0. Each A-fiber projects injectively (multiplication by 1 in the chain quotient), and their sum has dimension α n. This includes α=0. Suppose α>m and put s=α−m≥1 and L=Bm.

In D_0 use basis b_i, i=0,...,m−1. Let z_i be all m distinct m-th roots of unity (for m=1, z_0=1). Take m private pure labels E_B−z_i E_0, one at each b_i. This is genuine by the rotated endpoint adjacency in the physical graph theorem. Its projection on each chain is multiplication by x^B−z_i, from C[x]_{<A_ν} to C[x]_{<A_ν+B}, hence injective. The m private fibers contribute rank m n, and quotienting them leaves in each chain and each i the B-dimensional polynomial space modulo x^B−z_i. Polynomial division proves the identification exactly, including A=1.

## 2. Actual cyclic starts after a Fourier change of row basis

In each chain, the remaining rows form ⊕_{i=0}^{m−1} C[x]/(x^B−z_i). For degree d≥0 use x^d=z_i^{floor(d/B)} x^{d mod B}. A physical D_0 vector with i-th coefficient z_i^T gives, after the invertible Fourier basis change across all i for each residue d mod B, the single cyclic row at
   d+B T mod L.
Indeed the m coordinate vectors (z_i^k)_i, for k=0,...,m−1, form a Vandermonde basis. This row labelling is used independently in each chain; all transformations are invertible.

For any desired cyclic start p∈Z/L choose c=p mod B in [0,B−1], and T=(p−c)/B using representative 0≤p<L. An actual shared W label E_c+η e_c and D_0 vector ∑ z_i^T b_i has the following projected A columns:
- For s_A≥1 in chain ν: (1+η) times the unit row at p+s_A in that chain.
- For s_A=0 in chain ν: one unit row at p in chain ν, and ηγ times the unit row at p+A_{Pν} in chain Pν.
Here Γ=γP is exactly the first-to-last chain coupling in the physical A operator, and all row indices are taken mod L. This follows from the exact projection formulas and Fourier basis. In particular the same physical shared W and D_0 label generates every chain's columns simultaneously. We use η=0 for the easy cases, η=1 for the mixed case. We choose real γ>1 in the latter, and the weighted A operator is diagonalizable as proved in the quotient theorem.

The task now is to maximize the rank of the s remaining shared fibers on g copies of the L-cycle, with n columns per fiber.

## 3. Easy interval cases, including equal chain lengths

Let A_min and A_max be the smallest and largest actual chain lengths (equal if g_1=0). If s A_min≥L, choose starts p_j=j A_min mod L for j=0,...,s−1 and η=0. Each short interval of length A_min over these starts covers the entire cycle, so every chain row is spanned. Repeated starts, if present, are harmless for full rank; if desired the actual labels can subsequently be made distinct by a generic open perturbation. If s A_max≤L, choose starts p_j=j A_max (ordinary integers before wrap) and η=0. All intervals are disjoint in every chain, every column is independent. Both cases yield min(s n,g L). These include g_1=0 and all equality boundary cases. 

The only remaining case has g_0,g_1>0 and
   s A < L < s(A+1).
Write d=L−s A, so 1≤d≤s−1. There are s−d short gaps of length A and d long gaps of length A+1. Choose their cyclic order later by the queue schedule. Starting p_0=0, let successive p_j be their prefix sums. Since every gap is positive and the sum is L, the s starts are distinct mod L, including the return p_s=p_0. At all these shared labels use η=1.

## 4. Exact reduction after nonfirst pivot columns

In each short chain, the nonfirst columns at start p_j cover p_j+1,...,p_j+A−1. These intervals are disjoint. The unpivoted rows are every p_j and additionally the hole p_j+A for each long gap. Their count is s+d. In each long chain, the nonfirst columns cover p_j+1,...,p_j+A, disjoint, including p_{j+1} precisely when the current gap is short. The unpivoted rows are p_j exactly when the preceding gap is long, of count d. All pivot columns have coefficient 2, hence are independent and can be removed without affecting the remainder.

Let f_j∈C^g collect the coefficients of the first A columns (s_A=0) at start p_j. Decompose into short-chain coordinates S (dimension g_0) and long-chain coordinates U (dimension g_1). The remaining row equations in the kernel are exactly:
- If the gap from p_j to p_{j+1} is short: (f_{j+1})_S=−Γ_S f_j; (f_{j+1})_U is free.
- If the gap is long: Γ_S f_j=0 (the holes in the short chains); (f_{j+1})_S=0; (f_{j+1})_U=−Γ_U f_j.
All indices j are cyclic. To verify, the own short first row at p_j always survives; the own long first row survives if and only if the preceding gap is long. The shifted first component into a short target lands at p_j+A, which is the next start after a short gap and the extra hole after a long gap. Into a long target it lands at p_j+A+1, the next start after a long gap, or p_{j+1}+1 (a nonfirst pivot row) after a short gap. The latter pivot row exists because a long chain length A+1≥2. These account for every surviving row once, including A=1. The above equations incorporate γ into Γ.

There are I=(s−d)g_1 potential free input scalars at the short steps and O=d g_0 measured output scalars at the long steps. Their difference is
   I−O = s g_1−d g = s n−g L.
It suffices to show the cyclic system has kernel max(0,I−O).

## 5. Exact shift queue and greedy schedule

Choose P to be left cyclic rotation of the g coordinate positions by g_1, so Γ=γP for fixed γ>1. This is a permutation of the same actual chains, not a genericity assumption. Track the active coordinates arising from free inputs when started at the zero state. By induction they occupy a terminal interval of length k within the ordered g coordinates. This is because P moves them left by g_1, with any wrap forming a terminal interval. At a short step the surviving prefix S is retained and g_1 new free coordinates fill the tail U; thus
   k↦min(g,k+g_1),
with overflow max(0,k+g_1−g) old scalar paths discarded without measurement. At a long step the prefix S is measured and then set to zero, retaining the wrapped terminal coordinates; thus
   k↦max(0,k−g_0),
with unused measurements max(0,g_0−k). Signs and nonzero γ weights do not affect the active set. Every occupied coordinate contains one independent input scalar times a nonzero weight, since transitions are coordinate permutations followed by retention or deletion and fresh inputs enter new positions.

If I≤O, schedule the s−d short steps greedily whenever k≤g_0 (no overflow). Whenever some short steps remain but k>g_0, schedule a long step; it uses all g_0 measurements. Enough long steps are available: if they exhausted at that moment, all prior long steps had been fully used, and current k plus the remaining input count would contradict I≤O. Once all short steps have occurred, perform all remaining long steps. By the total count there are enough to drain the state to zero. No free path ever overflowed, and every input was measured within the one cycle.

If I≥O, schedule the d long steps greedily whenever k≥g_0 (no unused measurement). Whenever some long steps remain but k<g_0, perform a short step; it does not overflow because k+g_1<g. Enough short steps are available: if exhausted then, no earlier overflow occurred and the remaining measurement count would exceed the current k, contradicting I≥O. Once all long steps have occurred, perform every remaining short step. Therefore every measured output was fed by a distinct free input within the one cycle. Overflow and final active paths are permitted in this case.

This zero-start simulation certifies the rank of the actual cyclic linear system, with no omission of the final-to-first boundary. Consider its directed graph of scalar coordinate states f_j. A retained transition from f_j to f_{j+1} is a partial permutation with weight −γ. Every coordinate has indegree and outdegree at most one. A free input is a path source; a measured output terminates a path and imposes zero there; a dropped output is an unmeasured termination. Forced zero coordinates are zero path sources. Every component is a directed path or directed cycle. There is no merging of two input paths, so a measurement fed by an input imposes one independent scalar equation. A directed cycle of length ℓ has multiplier (−γ)^ℓ ≠1 because γ>1; it has only zero homogeneous solution. Consequently the cyclic solution space has exactly one degree of freedom for each free-input path not measured. In the I≤O schedule every input is measured before wrap; in the I≥O schedule all O measurements are fed before wrap. Additional paths through the cyclic boundary cannot merge or alter those facts. The dimension is precisely max(0,I−O), as claimed.

## 6. Exact rank and open physical witness

All nonfirst columns were independent, so the shared matrix kernel dimension is max(0,s n−g L). Its rank is min(s n,g L)=min((α−m)n,mH). Adding the private rank m n gives min(α n,m(n+H)). Every label in the construction is an actual pure W vector and actual D_0 vector; every old radial was an actual pure W×A mark. The matrix operations were invertible quotient coordinates, Fourier changes, constant pivots, and the exact path/cycle proof. A maximal-rank minor is therefore nonzero in the actual mark parameters. Together with the old radial rank condition this is a nonempty Zariski-open in the full physical parameters. This justifies common intersection with other separately established nonempty rank opens, but does not itself establish any of them.

The scope is arbitrary n≥g and H=B g with 1≤B≤q_0−1. In particular B=1 includes all H≤n; larger selected half-products reach arbitrary-width families H>n whenever the displayed divisibility holds. The theorem does not yet cover arbitrary H nonmultiple of a feasible B and does not assert a full old pure tangent rank, a whole proportional aspect interval, a Lean proof, or publication priority.
