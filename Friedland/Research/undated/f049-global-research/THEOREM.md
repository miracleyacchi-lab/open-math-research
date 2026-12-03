# F-049-global — Recovering all overcoverage relations and the complete one-axis first-order map

2026-12-02 JST. M (mathematical proofs), C (exact finite checks), Lean P (not verified), original Friedland conjecture O (open). Independent of the auxiliary marked-tangent theorems F031/F034 and F038. The exact three-normal theorem has overlap with consequences of earlier F034; the proof here is direct. No claim of literature novelty or new cases relative to every earlier theorem.

## 1. Setup and exact dimensions

Work over C. Let a,b>=3, B=(a-1)(b-1), 3<=r<=B+1. Take generic rank-one pairs x_i,y_i (i=1..r), and S=span(x_i tensor y_i). Put Q=(C^a tensor C^b)/S and V=Q*, d=ab-r, s=a+b-2, q=d-s=B+1-r>=0. In particular dim S=r generically by a coordinate-product specialization. Define N_i={H in V:H(x_i,-)=H(-,y_i)=0}. Then dim N_i=q generically: quotient out the marked first and second vectors, leaving a space of dimension (a-1)(b-1), and impose the remaining r-1 generic rank-one scalar evaluations. Their maximal independence follows by coordinate-product specialization. The same argument works simultaneously for every subset: for any I with m=|I|<=min(a,b),

    dim intersection_(i in I) N_i = max(0,D_I),
    D_I=(a-m)(b-m)-(r-m)=d-ms+m(m-1).

For I empty this is V. All the required rank-open loci are nonempty and simultaneously attainable (product of nonzero polynomial minors). No assertions at arbitrary specializations beyond the evident dimension upper/lower bounds.

Choose surjections P_i:V -> V/N_i, identifying their targets with C^s when a basis is needed. Let I_1,...,I_c partition all r labels, empty groups allowed, m_g=|I_g|<=min(a,b). Define A_g:V -> direct_sum_(i in I_g) V/N_i, H -> (P_iH)_i. M_g=ker A_g, C_g=coker A_g. By the formula above,

    dim M_g=max(0,D_g),
    dim C_g=m_g*s-d+max(0,D_g)=m_g(m_g-1)+max(0,-D_g).

Thus, with Delta0=sum dim M_g, C0=sum dim C_g, and sigma=r(a+b+c-2)-abc, the exact identity C0-Delta0=sigma holds. In a perfect format C0=Delta0. F048's pure-pair count omitted the additional max(0,-D_g) relations. The overcoverage barrier proved there is a barrier to that pure-pair certificate, NOT a count obstruction to the full first derivative.

## 2. Where the hidden relations come from: a canonical short exact sequence

Let T_i=(C^a tensor y_i)+(x_i tensor C^b) be the ordinary two-factor affine tangent space and S_i=span(x_i tensor y_i). For a fixed group I put T_I=sum T_i and S_I=span_(i in I)(x_i tensor y_i). On the generic locus T_i intersect S=S_i because T_i has dimension s+1 and its image U_i in Q is N_i^perp of dimension s. Thus identify T_i/S_i with U_i. The dual C_I* is the relation space of the U_i: tuples (u_i) with sum u_i=0 in Q.

The natural map direct_sum_(i in I) T_i/S_i -> T_I/S_I is surjective. Since x_i and y_i in a group are independent, dim T_I=m(a+b-m), so its kernel K_pure has dimension m(m-1). For each ordered i!=j in I, the cross product x_i tensor y_j belongs to both T_i and T_j and supplies a relation with opposite signs in those summands. These m(m-1) relations are independent (in the coordinate bases given by the two independent lists, the distinct cross-products in each summand are independent modulo S_i). They form a basis of K_pure.

Compose the natural map with projection T_I/S_I -> Q. Its kernel is C_I*. This gives the exact sequence

    0 -> K_pure -> C_I* -> (T_I intersect S)/S_I -> 0.

The last space has dimension max(0,-D_I). Indeed modulo T_I the external r-m product points project into (C^a/span x_i) tensor (C^b/span y_i), dimension (a-m)(b-m), and generically have maximal possible span. Their scalar linear dependencies lift to the extra relations. More explicitly if sum_(j outside I) gamma_j x_j tensor y_j belongs to T_I, express it as a sum of elements of T_i. Their images modulo S form a relation in C_I*, well defined modulo the pure relations. This accounts for ALL hidden surplus, not just a lower bound.

## 3. The complete first-order transfer matrix

For i in I_g take third factor

    z_i(eps)=e_g+eps sum_h w_ih e_h.

For a dual tensor H identify its third-coordinate slices H_h in (C^a tensor C^b)*. The third-factor variation imposes H_h in V for EVERY h, giving rc independent scalar conditions. On V^c, the actual remaining conditions are exactly

    P_i(H_g+eps sum_h w_ih H_h)=0, i in I_g.

This is the linear matrix B(eps)=B0+eps B1, with B0 direct sum A_g after grouping rows. Define the transfer R_w:direct_sum M_h -> direct_sum C_g by

    (H_h) -> ( [(sum_h w_ih P_i H_h)_(i in I_g)] )_g.

The square brackets mean quotient by im A_g. It is exactly the entire projected derivative of the reduced original matrix, not a subset of cross-product equations. In matrices, take M_h a basis matrix of ker A_h, and L_g a basis matrix for ker A_g^T, then R_w[g,h]=L_g^T stack_(i in I_g)(w_ih P_i) M_h. Adding a constant to w_ih for all i of a fixed group changes this block by zero (it adds an im A_g vector).

The true generic Jacobian rank f(r) obeys

    f(r) >= abc-Delta0+rank(R_w).

Proof: choose a maximal initial pivot block and invertible row/column transformations complementary to the two kernels. Its Schur complement has leading coefficient eps R_w, up to invertible basis changes. A rank k minor of R_w gives a nonzero leading coefficient of a k-minor of that Schur complement, hence rank over C(eps)>=rank B0+k. Restore the rc scalar constraints, and specialize eps to a nonzero complex (or rational for rational factors) avoiding zeros of a maximal minor. In particular R_w injective suffices for full original spanning. If rank R_w=min(C0,Delta0) it certifies the expected rank, even in subabundant cases. At perfect formats this is a square matrix after taking quotient bases. The dimensions alone do not prove its injectivity.

For pure cross relations the transpose yields precisely (w_ih-w_jh) times evaluation at x_i,y_j in target h. These are only the first term of the exact sequence in Section 2. The full relation matrix contains ALL the additional max(0,-D_g) relations, including those induced by dependencies of external products. For a group of size m with m-1 available empty target slices, all of its relations can be exported injectively in the transpose: choose distinct target directions and w_{i,h_j}=delta_{ij} for i,j=2..m, w for i=1 zero. The target spaces are V and the map sends (u_i) to (u_2,...,u_m), which is injective since sum u_i=0. Thus there is no intrinsic loss of the hidden surplus in a first-order transfer; simultaneous restriction to nonempty target residuals is the remaining issue.

### Exact elimination, without taking a limit

Split the groups into source groups G and target groups T. Require no perturbations for target groups and allow source factors to shift only into target directions. The target conditions impose H_h in M_h. For each source g, A_g H_g is prescribed as -eps times the corresponding stack of target evaluations. For eps!=0 solvability is equivalent to the quotient condition R_{G,T}(H_T)=0. Each solution space in H_g is an affine translate of M_g. Thus the actual corank for this specialization is EXACTLY

    sum_(g in G) dim M_g + dim ker R_{G,T}.

If all source groups are overcovered (M_g=0), this is simply dim ker R_{G,T}. No higher-order analysis is needed for this source-target specialization. This statement is not an assertion that every original generic full-rank point can be put in this restricted form.

## 4. A direct proof of the exact three-normal sum theorem

For every a,b>=3 and 3<=r<=B+1, any three of the generic N_i satisfy

    dim(N_i+N_j+N_k)=min(d,3q).

This agrees with consequences of F034, but the following coordinate proof does not use it. Specialize the selected three pairs to (e_1,f_1),(e_2,f_2),(e_3,f_3). Let V0 be the matrix space with these three diagonal cells zero. E_i subset V0 kills row and column i. All three E_i have dimension B-2 and span V0: any allowed cell avoids at least one of the three labels. Let K0=ker(E_1 plus E_2 plus E_3 -> V0 by sum). It consists of coefficient triples at each cell, with zero in disallowed labels and sum zero. Put A=a-3, B'=b-3, and L={v in C^3:sum v_i=0}. There are three types of cells:
- A*B' cells in the outside rectangle, each with a full L (2 dimensions).
- 3(A+B') cells in the two strips between the first 3 indices and the outside indices, each with line L_i={v in L:v_i=0} corresponding to its marked row or column. Any two distinct such lines are independent.
- The remaining marked 3-by-3 cells have no relation variables.
Hence dim K0=2AB'+3(A+B').

Each additional scalar pair (x,y) gives the L-valued evaluation of the relation tuple, at most two independent conditions on K0. We construct an ordered list of pairs whose EVERY prefix of t pairs has rank min(2t,dim K0) on K0. First, one coordinate pair per outside cell kills all its two variables. Then process outside columns in pairs v,w. For their 3-by-2 marked-row strip use three pairs

    (e_1+e_2,f_v), (e_2+e_3,f_w), (e_3+e_1,f_v+f_w).

The first kills the variables (1,v),(2,v) because their lines are independent; the second kills (2,w),(3,w). The third then kills (3,v),(1,w), also independent. Each increases rank by exactly two. For pairs of outside rows use the transposed construction.

If both A and B' are odd, let u and v be the unused outside row and column. Use (e_i+e_u,f_v+f_{pi(i)}) for i=1,2,3 and a cyclic derangement pi. The cross cells (i,pi(i)) have no relation variables, (u,v) already zero, and the remaining two line variables have distinct labels. Hence each adds two independent constraints. If exactly one of A,B' is odd, the remaining three line variables are killed by a pair of constraints then a single constraint (put that last). This constructs ceil(dim K0/2) pairs, giving the required rank for all prefixes and arbitrary longer lists. This is an explicit mathematical construction, not extrapolation from small cases.

Now impose the r-3 additional generic scalar evaluations on E_i and V0. Independently, all individual evaluation ranks are maximal, so each E_i cuts down to q=B+1-r and V0 to d=ab-r. The constructed prefix proves that the restriction to K0 generically has rank min(2(r-3),dim K0). Simultaneously take the nonempty open conditions, even though the explicit prefix witnesses need not themselves make all the individual evaluation ranks maximal. The kernel of the sum map on the three N_i is precisely the kernel of those additional evaluations on K0. Its dimension is max(0,dim K0-2(r-3))=max(0,3q-d). The theorem follows. Relabeling gives the simultaneous statement for every triple.

## 5. Rank-sharp recovery of overcoverage from a double group to a singleton

For two labels i,j and a singleton k in two third-coordinate directions take z_i=e_g,z_j=e_g+eps e_h,z_k=e_h. All other factors still impose the common V scalar restrictions. On these two slices the exact dual conditions are

    H_g in N_i, H_g+eps H_h in N_j, H_h in N_k.

By the exact source-target elimination, the transfer condition on H_h is H_h in N_i+N_j. Its rank on N_k is

    q - dim(N_k intersect (N_i+N_j))
    = q + (2q-d+2)_+ - (3q-d)_+.

Here x_+=max(0,x); dim N_i intersect N_j=(2q-d+2)_+ by Section 1, and Section 4 determines the sum rank. Equivalently the actual corank of these two slices is (3q-d)_+. This includes all extra surplus of an overcovered double group when the target deficit permits. In particular if d=3q (perfect three labels for two slices) with q>=2, the double's initial signed deficit is 2-q and the singleton's deficit q. Transfer gains precisely q dimensions: the two pure cross relations plus the q-2 hidden relations. A direction difference to the singleton recovers them at FIRST ORDER. No independent assumptions on arbitrary normal subspaces are used.

### Global consequence for every c<=r<=2c in this range

Let h=r-c and k=min(h,c-h). Use h double groups and c-h singleton groups. Pair k doubles with k singletons by the previous construction, leaving the others unperturbed. A common generic first/second factor choice simultaneously realizes all the three-normal and intersection rank conditions. Third-coordinate supports of the paired blocks are disjoint, so the remaining annihilator splits as a direct sum. This yields the unconditional bound

    f(r) >= abc - [ k*(3q-d)_+ + (h-k)*(2q-d+2)_+ + (c-h-k)*q ].

If r=3c/2 (c even), all labels can be put in triple blocks on two slices, and the formula is EXACTLY the ordinary expected rank min(abc,r(a+b+c-2)). If r>=3c/2, q<=d/3, then the bound gives full rank (since s>=4 implies (2q-d+2)_+=0 in this range). These conclusions apply in the stated r<=B+1 range; they do not prove all formats or all rational ratios. This direct normal-space proof overlaps earlier width-2 marked-tangent results.

### The explicit F047/F048 overcoverage family is recovered uniformly

For all n=6t, t>=1, let a=b=n, c=2n^2/3-2n+2, r=n^2-3(n-1)=3c/2. Then d=3(n-1), q=n-1, D_double=3-n<0. All dimensions ordered critical, r(a+b+c-2)=abc and r is odd. The pure-coordinate and pure-pair certificates of F047/F048 cannot solve this grouping, but the complete first-order transfer above fills the q-dimensional deficit of each singleton with the two pure and n-3 additional overcoverage relations from its double group. Thus grank_C(n,n,2n^2/3-2n+2)=n^2-3(n-1) for every t>=1. This is a uniform proof using this method, not a new family relative to all previous project theorems or literature.

## 6. Executed exact evidence and interpretation

Files verify_F049.py and audit_transfer.py use NumPy 2.3.5 and Numba exact modular RREF. All commands executed; no floating point ranks. The scripts are self-contained together. See verification.log and audit.log.
- 940 explicit three-normal prefix rank checks (470 over each of GF1009 and GF1013), plus 44 generic three-normal sum-rank checks, all pass.
- 22 formats over each of the two primes: 20 nonexceptional examples with overcovered groups, plus the known defective (3,3,3) and (3,5,5). The complete projected derivative attains all initial deficit in all 40 nonexceptional runs, all at first random W choice. Eight of these runs independently compute the full original Jacobian; all full. The 4 exceptional original matrices have rank 26/27 and 74/75 as applicable, with one residual dimension after the first derivative. Finite deficient ranks are not proofs of characteristic-zero deficiency. Other runs compute exact reduced finite-epsilon ranks when indicated, or projected rank only, distinguished by actual=None in log. For (6,6,14), initial rank469/504, deficit35, pure count14, extra21, projected35/35; for (6,6,20), initial688/720, deficit32, pure8, extra24, projected32/32. Actual integer polynomial full-minor lifting is valid even for projected-only successful runs: over GF(p)(eps) full rank of reduced equations is equivalent to full actual Jacobian rank, so some coefficient of an integer maximal minor is nonzero mod p and hence nonzero over C. No need to assume arbitrary modular rank profiles lift.
- 18 independent audits (9 each prime, including two unbalanced partitions with empty groups): full left/right kernel projection of the actual reduced B0,B1 agrees with the grouped transfer rank. The pure relation vectors form the predicted independent subspace, and external-product quotient dependency dimension equals max(-D_g,0) for every tested group. For (5,8,8), pure projected rank20, full21; (6,6,14) 14->35; (6,6,20) 8->32, (6,9,13) 30->36 in both fields. The subabundant unbalanced test (5,6,8),r13 yields projected18/37 (full expected row rank, not full ambient). 
- Separate 120 deterministic randomly selected distinct ordered formats (4<=a<=10,b<min(a+5,14), b<=c<=min((a-1)(b-1),50), abc<=4000), GF1009: 120/120 reach full projected rank, 101 have overcovered groups; 80 of these have a pure-pair total count insufficient for initial deficit, recovered by complete transfer. Some formats overlap the preceding 20, so do not claim 160 distinct new solved formats. This screen suggests that arbitrary generic w on balanced groups may be a powerful global route, but is NOT a proof for all parameters.

No Lean/lake executable found; no new Lean acceptance or official PR modification. F046–F048 notes and archives confirmed locally by SHA256, archive CRCs pass; remote ledger/proof retrieval returned intermittent HTTP429 and F048 proof path returned 404. The remote integration status must be confirmed independently.

Sources: Friedland, On the generic and typical ranks of 3-tensors, LAA 436 (2012), 478–497, arXiv:0805.3777 Conj. 5.1; current https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ (isGenericRank_of_le_critical). Related secant variety specialization and induction: Abo–Ottaviani–Peterson, Trans AMS 361 (2009), 767–792, arXiv:math/0607191. The general surplus-transfer proof here is not attributed to these papers.

Remaining central question: prove maximal rank of R_w at expected r for a suitable (e.g. balanced) grouping for every critical format except known exceptions, or identify failures and handle them by higher-order/other constructions. The extra overcoverage budget is now fully accounted for, but generic independence of the entire transfer matrix remains unproved. Friedland's conjecture is not solved.
