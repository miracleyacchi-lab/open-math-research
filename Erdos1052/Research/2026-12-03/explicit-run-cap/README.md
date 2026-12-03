# Erdős 1052 — explicit elementary bounds from a leaf/switch budget

2026-12-03 JST. M = mathematical proof, C = executed exact finite checks, P = uncompiled Lean candidate, O = open. Original H2 remains unproved. The new result replaces the previous terminating-search bound from a leaf/switch budget by an explicit recursive integer bound, with no use of a Diophantine approximation theorem or a compactness argument. It does **not** supply a uniform budget for actual H2 solutions. No new absolute H2 exclusion is claimed.

## Provenance

Read locally retained switch_rank_20261203, reverse_ray_20261202 and unconditional_audit_20261202 reports. Historical H2 blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and upstream parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. No GitHub communication, remote ledger update, assignment/lease/official submission change, or fresh upstream novelty audit. Public context: https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052 list the original problem open. The December 2026 special-exponent report does not establish this H2. All mathematics below is self-contained; no external literature theorem is invoked. Earlier leaf/switch and S-unit results are not counted again.

## 1. Definitions and statement

Let P be a finite complete ordinary prime forest: distinct primes p other than 2,5, p+1=2^h*5^t*prod(children), h>=1,t>=0, each ordinary child occurs with exponent one and has at most one parent. Process vertices in increasing order. Let R_i be the product of the unused roots of the prefix, N_i the product of its smooth multipliers, F_i=N_i/R_i, with empty prefix R_0=N_0=1. Let L count leaves; S counts adjacent unary insertions where the second does not consume the first vertex. Set J>=1 with L+S<=J. A unary run is a maximal consecutive chain of unary insertions, each after the first consuming its predecessor. A nonunary insertion (leaf or branch) forms a separate block.

Fix rational T=A/B>1, A,B positive integers, and consider only forests with F_final<T. Define the following entirely explicit (extremely large) integers. `bits(A)` denotes floor(log2 A)+1. For P0>=2 let

    K = bits(A)+3,
    D = 4*A*J*P0^J,
    M = 5*A*J*P0^J,
    H(x) = x * M^(2*K + D*(x*M^(2*K)+1)),
    G(P0) = 1 + 4*A*J*(H^(K+1)(P0))^J.

Here H^(k) means k-fold composition, and D,M are held fixed at the current P0 throughout those K+1 iterations. Define

    Pstar(T,J) = G^(4*J)(2),
    delta(T,J) = 1/(2*B*Pstar(T,J)^J).

The claim is T-F_final >= delta(T,J) for **every** such forest. The formula depends on the chosen positive integral representation A/B; it works without reducing the fraction. The empty forest is included. If J=0, the only forest is empty and one uses delta(T,0)=T-1. The formula is not evaluated at huge sizes or advertised as practical.

## 2. Pruning rule and bounded residuals

Select one child of every nonleaf. This partitions the forest into L upward chains from distinct leaves. Along a chain q-1>=2(p-1). Thus the reciprocal sum of labels >=q, in any continuation after a prefix whose next label is q, is at most 2L/(q-1). The product difference satisfies F_final-F_i <= F_final*sum_remaining(1/p) (by 1-prod(1+1/p)^(-1)<=sum 1/(p+1)). If g=T-F_i and q-1>4TJ/g, then F_final-F_i<g/2. Stop the prefix immediately before the first such transition. All retained transitions obey q-1<=4TJ/g. They include all vertices if no transition is stopped.

Put r_i=A R_i-B N_i>0. Since g=r_i/(B R_i), at every retained transition

    q <= 1+4AJ R_i/r_i <= 1+4AJ R_i.        (1)

At a nonempty prefix with a retained successor, if the largest inserted label is P_i, q-1>=P_i and

    r_i <= 4AJ R_i/P_i.                    (2)

There are at most L<=J unused roots, hence R_i<=P_i^J. If a unary run starts with the active root p<=P0 and the product of all other roots Q, then Q<=P0^J and Q remains constant throughout the run. At every state of this run having a retained successor, R_i=Q p_i with p_i<=P_i, so (2) gives 1<=r_i<=4AJ Q<=D. This includes its initial state. Exclude the final transition of the run for the moment: all endpoint states of the earlier transitions have retained successors and therefore satisfy the residual bound. The excluded transition will be handled with (1). This avoids assuming the bound at a terminal or pruned prefix.

Write c=AQ. At each of the earlier unary transitions, p'=m p-1, N'=m N with m=2^h5^t, so exactly

    r'+c=m*r.                             (3)

Since both residuals are positive integers <=D, m<=(D+c)/r<=D+c<=M. Thus all earlier transitions have both bounded states and bounded smooth multipliers. This is the point where a bounded leaf/switch budget is used; it is not established for arbitrary H2.

## 3. Explicit length of a reverse-deterministic segment

Consider a sequence of primes p_i not 2 or5 with p_{i+1}=m_i p_i-1 and a sequence of states r_i in [1,D] with (3) for fixed c. Within a segment assume that each state has at most one legal predecessor, and the multiplier for a legal edge is fixed by its endpoints. Then the number of edges is at most D(p_start+1).

Proof: view states as vertices in a directed graph of indegree at most one, restricting to the allowed valuation class and multipliers. If there is no repeated state, the path has fewer than D edges. Otherwise, backward uniqueness propagates the first repetition back to the initial state. The initial state lies on a directed cycle of length at most D. The walk can follow complete copies of this cycle, then a partial copy and an exit. After exit it cannot return to the cycle or have a further repetition (a repeated state would propagate back to the start). The exit portion has at most D edges. On a full cycle the prime transformation is p -> C*p-E with C a product of smooth multipliers and E positive. Since gcd(C,p_start)=1, this affine transformation is a permutation modulo the prime p_start. It sends zero back to zero within at most p_start iterations. Each actual step strictly increases the label. Thus p_start full cycles are impossible: a later larger prime would be divisible by p_start. There are fewer than p_start full copies. Counting the partial copy and exit gives the stated safe bound D(p_start+1). This is a finite path theorem, not an assertion about an arbitrary infinite product of several rays.

## 4. Saturation of valuations and explicit bound for a run

Because Q is a product of ordinary primes, alpha=v2(c)=v2(A), beta=v5(c)=v5(A). The residual has form r_i=c*p_i-B*N_i. Once v2(B*N_i)>alpha, v2(r_i)=alpha since p_i is odd; thereafter the equality persists. At most alpha+1 edges precede this saturation because every h>=1. Similarly, once v5(B*N_i)>beta, v5(r_i)=beta persists. Before 5-saturation at most beta+1 edges with t>0 occur (including the crossing edge if any). Between them are pure-power-of-two segments. If 5-saturation has occurred, the rest is one mixed segment. The early pre-2-saturation edges and the unsaturated 5-charged edges together are at most alpha+beta+2<2K. There are at most beta+3<=K deterministic segments, with a possible exceptional suffix. This also covers runs which end before either saturation. Values alpha,beta may be zero.

On a pure segment after 2-saturation, the exact equality (3) forces h=v2(r'+c)-alpha. Hence r=(r'+c)/2^h is the only possible predecessor. On a mixed segment after both saturations, also t=v5(r'+c)-beta, so again predecessor and multiplier are uniquely recovered. Within each segment the graph has indegree <=1, and the preceding section applies.

If a current upper bound on the prime label is x, allocate (overgenerously) all 2K exceptional steps before each deterministic segment. The next starting label is at most z=x*M^(2K). Its deterministic segment has at most D(z+1) edges, with all multipliers <=M. Thus its final label is <=z*M^(D(z+1))=H(x). This bound also covers exceptional-only stretches. There are at most K segments and possibly a trailing exceptional stretch. Consequently H^(K+1)(P0) bounds all labels before the excluded final transition of the unary run. By (1), the excluded last label is <=1+4AJ*(H^(K+1)(P0))^J=G(P0). A single nonunary step also obeys this bound directly by (1). Monotonicity of the displayed functions on positive integers justifies iterating these bounds from any upper bound on the preceding maximum label.

There are at most L-1 branching vertices, since a leaf adds one root and a branch consumes at least two and creates one. There are at most 2L-1 nonunary vertices, at most 2L unary-only segments, and at most S+2L unary runs. Hence the number of blocks is <=4L+S<=4J. A retained prefix has no more blocks, leaves, or switches than the full forest. Starting with P0=2, every retained prefix has labels <=Pstar(T,J). This bound on label sizes is only for retained prefixes, NOT for arbitrary pruned huge labels. At the last retained prefix the gap is at least 1/(B R_i)>=1/(B Pstar^J). If there is a pruned continuation the final gap is > half that gap; if no pruning, it is the gap itself. This proves Section 1's explicit uniform delta for every finite forest with F<T and the budget J. No actual evaluation of its enormous value is necessary for the proof.

## 5. Consequence for both source exponents (M)

For an actual exact two-source balance with positive a,e,

    F(P)=2/((1+2^(-a))*(1+5^(-e))).

Let P2=Pstar(2,J) with A=2,B=1 and m=bits(12*P2^J). If both a,e>=m, then 2-F<=6*2^(-m)<delta(2,J), impossible. Thus a<m or e<m. For each base b in {2,5} and d in [1,m-1], set T_bd=2*b^d/(b^d+1)=A_bd/B_bd (any positive integral fraction representation). If the exponent for one source is d and the other exponent is f, then T_bd-F(P)<2*2^(-f) because the other base is at least 2. Define

    C(J)=max({m} union {bits(4*B_bd*Pstar(T_bd,J)^J): b=2,5, 1<=d<m}).

Every actual solution with L+S<=J satisfies max(a,e)<C(J). This is an explicit elementary upper bound rather than merely a terminating prefix search. It avoids using the prior X/e bounds or source-specific forest projection. The prior S-unit rank bound, if accepted separately, may be substituted for J, but is not needed in this argument. If J=0 then F=1, while a,e>=1 give F>=2/(1.5*1.2)>1, so no solution. All original H2 parity filters are compatible with this reasoning but not needed.

The missing unconditional assertion remains J<=J0 for all original H2 solutions (or some other contradiction to every divergent sequence). No argument here supplies J0. This is not a proof of H2 or a claim that the unproved rank bound follows from source smoothness. The exact source-terminal residual is small but interior residuals involve arbitrary other-root products. Reverse determinism for an individual run does not imply determinism at a switch or a branching event.

## 6. Executed checks and Lean status (C/P)

`audit.py` enumerates 114 actual finite unique-parent forests with labels <=43 (including empty), using subset masks and exact factorization, and six rational targets. `verify.py` independently enumerates by ascending DFS and computes products directly rather than relying on the recurrence. They both verify the pruning and residual identities, generic next-label bound, block count, and graph inversions. Both independently enumerate the saturated-state graphs for c=1..80,D=4c, pure and mixed modes, and check affine cycles modulo eight small primes. Results identical:

    forests=114, target_cases=490, prefixes=2312,
    unpruned_steps=1822, prunes=100, unary_steps=586, block_checks=1822,
    predecessor_states=7112, predecessor_edges=7112, cycles=487,
    affine_returns=3896.

Graph states are allowed composite residual integers. These finite checks support arithmetic and counting identities; they are not the proof of the universal bound. `bash RUN.sh` reproduces the two JSONs byte-for-byte. The recursion itself is intentionally not numerically evaluated for giant bounds. `ExplicitRunArithmetic.lean` contains only elementary candidate lemmas (residual update, multiplier bound, pure dyadic reverse uniqueness), no `sorry` or extra axioms in the text. Lean/lake unavailable; file not compiled, not an accepted formal result, and not a complete H2 submission. No new K and no axiom audit.
