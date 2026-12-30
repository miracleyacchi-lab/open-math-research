# Evaluation-root quotient with true full tangent owners, and macro integer criterion

30 December 2026 JST. Exact algebraic/combinatorial reduction for macro-block noncoordinate approach. Uses parent's general elementary pure evaluation-kernel induction (all actual node forms full spark and q≤sum factor dims−1, partition graph feasible connected) and the established true macro block tangent decomposition. This proves a sufficient exact integer criterion; it does not claim all macro counts can already be found.

## 1. Actual local mixed quotient with full owners

Let an actual local base cube have dimensions g_i≥1 (allow singleton macro axes), N0=prod g_i, S0=sum(g_i−1). Choose q0 integer with 0≤q0≤S0 and q0<N0. For q0>0 choose q0 distinct common evaluation node labels s=1,…,q0 in each factor polynomial space C[t]_{<g_i}, with all evaluation form lists full spark (any ≤g_i independent). Define the linear quotient

    L(⊗_i a_i)_s = ∏_i a_i(λ_s).

This uses actual factor polynomials (choice of coordinate basis). It is onto: univariate products span degrees through S0, and q0≤S0 gives evaluation onto distinct nodes. By the elementary feasible-partition pure-kernel induction, ker L is spanned by genuine pure zero products, exactly N0−q0 independent pure radicals can be selected. This holds also if some g_i=1: their allowed root capacity g_i−1=0, so label partitions assign no roots there; the same partition move argument works across positive-capacity axes (if only one positive-capacity axis, unique feasible partition at each stage).

**Full reduced tangent at actual pure kernel marks.** For each feasible partition I_i of all q0 nodes with |I_i|≤g_i−1, choose factor polynomials a_i vanishing on I_i and nonzero at all other nodes (nonempty open in the corresponding factor root subspace, by fullspark). Then product zero at every node, exactly one factor zero at each. At a varied factor i, derivative evaluations vanish on other factors' assigned nodes and on its assigned nodes equal ∏_{j≠i} a_j(λ_s) times the independent evaluations of the varied polynomial at those |I_i| nodes. Since |I_i|≤g_i−1, these can realize arbitrary coordinates on I_i. Across factors gives all C^{q0}. Therefore actual reduced tangent image of such a kernel pure mark is **the entire quotient Q0**, of dimension q0. For q0=S0 this is precisely full reduced tangent dimension S0. For q0<S0 this may lose source columns, but is sufficient for full-row proofs.

The pure products with exactly those zero patterns form a dense open subset of each feasible product subspace (each factor's nonzero and no-extra-zero conditions). Their linear span equals that whole tensor subspace: a linear form vanishing on dense pure products vanishes on all of them, and all pure products span. The pure-kernel lemma then implies such **full-quotient-tangent actual pure points span ker L**. We may select a basis of ker L entirely from these points, and designate any r≤N0−q0 of them as active full owners. No active owner marks are arbitrary outside the actual radial span.

For q0=0 take a coordinate pure radial basis of whole local cube, every tangent image zero, consistent.

**External directional fibers.** An external label varying full factor i has independent actual nonmoving factor vectors at this local witness. Its image in Q0 can be any chosen coordinate subspace of dimension min(g_i,q0): if q0≤g_i choose all nonmoving factors nonzero at every node, varying evaluation covers all q0. If q0>g_i, choose a prescribed g_i-coordinate subset, partition the other q0−g_i nodes among the other factors with |I_j|≤g_j−1, possible by q0≤S0<g_i+sum_{j≠i}(g_j−1). Choose their root polynomials vanishing exactly these subsets and nonzero on included nodes. Varying factor evaluations then give all selected g_i coordinates. This is the parent's actual evaluation projection lemma.

For true last dimension D, designate r full local owners and e_i external directional labels of orientation i. If r≥D, choose D true last basis vectors on full owner subset; they already fill Q0×last. If r<D, choose r actual last basis vectors giving r full quotient slices, independently assign external labels to remaining D−r last space. Choose their coordinate subsets of size min(g_i,q0) cyclically: advance through q0 channel positions by each label's size, within label distinct. Global loads differ by at most one. With actual full-spark last vectors in remaining space, reduced external rank is min(q0(D−r),sum_i min(g_i,q0)e_i). Hence in all cases local rank

    min(q0 D, r q0 + sum_i min(g_i,q0)e_i).

This is an actual nonzero-minor witness on genuine pure radial parameters, actual local internal owner factors and true external nonmoving factors, with actual last vectors. In column problems if q0=S0 for local owners and q0≥g_i for every external orientation present, the second argument is the true source count, not a weakened dimension. In row problems partial reduced tangent ranks are fine.

## 2. Macro partition sufficient criterion (all actual marks, no quotient substitution)

Take a base Segre of three actual factors (general factor count analogous). Split each factor into direct sums of coordinate blocks of arbitrary positive integer widths {a_u},{b_v},{c_w}, so actual base cube cells X=(u,v,w) have N_X=a_u b_v c_w and S_X=a_u+b_v+c_w−3. Tensor coordinates decompose as direct sum of all cells. Choose nonnegative integer r_X active owner counts and q_X local quotient widths, with

    0≤q_X≤S_X, q_X<N_X, r_X≤N_X−q_X,
    sum_X r_X=M, sum_X q_X=q.

For g_i=1 all factors trivial N_X=1,S_X=0, allowed q_X=0 and r_X≤1; no internal tangent but external directions can be mapped to zero row space. Put p_X=N_X−q_X, so total p=N−q actual radial marks across all cells. Each local active mark is a genuine pure point supported in its internal macro cell, and all passive radial marks supported in cells. Their direct sum ensures p independent true radials.

For each cell X, its r_X local owners give true internal affine tangent reduced dimension per source S_X (if local column quotient full). External labels arrive from every active owner in a cell differing from X in exactly one block coordinate, with that entire target factor block as its varying orientation and other factor vectors those actual of the owner. These are actual independent direction columns of a full tangent when the varied factor splits into its coordinate blocks. No external labels at X from cells differing in two or three block coordinates. Let E_A(X),E_B(X),E_C(X) sum owner counts in the cell's macro lines excluding itself. Define the true column load

    L_X = r_X S_X + a_u E_A(X)+b_v E_B(X)+c_w E_C(X).

Writing L_A=sum line r INCLUDING X, similarly L_B,L_C, this equals

    a_u L_A(v,w)+b_v L_B(u,w)+c_w L_C(u,v)−3 r_X.

The sum over all cubes is exactly M S, where S=sum global factor dims−3: each active owner contributes its own internal S_X directions and exactly the other block widths along each true factor across external cells.

**Column sufficient condition.** For every cell with r_X>0 require q_X=S_X. For every external orientation with E_i(X)>0 require q_X≥ its actual block width. Require all local true L_X≤q_X D. Then the local theorem gives independence of ALL true reduced source columns at every cell. A q_X=0 cell can have no nonzero source directions (r_X may be nonzero only if S_X=0 and no external arrivals). Thus after quotienting full radial fibers, total source rank M S. Radial rank pD added gives the expected global column rank.

**Row sufficient condition.** At every cell require

    r_X q_X + min(a_u,q_X)E_A(X)
              + min(b_v,q_X)E_B(X)
              + min(c_w,q_X)E_C(X) ≥ q_X D.

Then the local theorem fills that whole local quotient×D, giving full global rank. Cells with q_X=0 automatically satisfied; local full source columns may be dependent in this sign.

**Common actual marks.** Each local witness is a nonempty rank open condition on the same global physical parameter product: owner factors supported in their chosen macro cells, passive radial factors supported in their cells, and each owner's true last vector. For a given local witness its internal owners and passive radials can be chosen as above. External labels at this target cell are from distinct actual owners (an owner differing in one block gives exactly one orientation at that cell), and their actual nonmoving factor parameters and last vectors can independently realize the local witness. Other cells' parameters may be chosen arbitrarily in this local specialization. This proves nonemptiness of each target-cell open; their finite intersection is nonempty by irreducibility. Therefore no use of physically inconsistent local projections in the simultaneous global existence claim. If active/pure radial parameters elsewhere would not yet meet ranks in one local specialization, that is immaterial to the open-intersection argument. Every actual full owner mark remains one pure label shared across its target cells in the final common tuple. No counting of local rank without actual simultaneous compatibility.

This exact sufficient integer criterion can be tested or optimized. The central unresolved step is finding macro partitions and integer arrays r_X,q_X for arbitrary true q,M,D (especially perfect primitive qD=MS). At perfect rank every local true capacity must be exact, nonzero q_X at local owners must equal S_X, external actual widths must not be compressed. Assigning isolated groups of exactly D owners only covers q multiples of global S (ordinary sign-compatible case); fractional groups require genuine congruence-compatible macro interactions, not solved here. This source does not assert a general AOP theorem.

## 3. Relation to repeated-node extension

Parent's further proposed pure-kernel induction for evaluation tuples with repeated node labels across rows and q>S0 could permit q_X>S_X while retaining active full tangent rank. Such a lift would be particularly valuable at imperfect macro cells; the current proof deliberately uses only independent node lists and q_X≤S_X. It does not assert that arbitrary overcomplete-root evaluation tuples have pure-spanned kernels or full active tangents; those require their own feasible-cover connectedness and actual rank proofs.
