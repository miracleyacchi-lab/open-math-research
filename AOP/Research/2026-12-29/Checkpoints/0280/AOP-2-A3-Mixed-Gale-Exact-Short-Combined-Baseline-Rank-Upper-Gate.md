# Exact mixed short-block baseline rank in the a3 Gale pole transfer

30 December 2026 JST. Immutable addendum to `AOP-2-A3-Mixed-Gale-Pole-Blocks-Actual-CrossTransfer-And-Tied-Diagonal.md`. Gives a new exact upper rank subfamily, and exact source/cokernel counts in the remaining mixed transfer. No joint transfer maximum-rank claim.

Use the preceding mixed notation p=k u+h with 0<h<u, P=k+1, kq<v<Pq, short group size s0=2k+1, long group size s1=2k+3, Δ=v-kq∈(0,q), w=q-Δ. Physical groups partition r=u+2p labels. Use the actual baseline X groups, same P poles, literal L and diagonal map, and Y as freely variable. As previously, all F_s short have rank k and F_h long invertible on a nonempty common open. B_*:V→C^P⊗C^q injective generic (proved using either previous dominance or rational evaluation stack).

## 1. Exact short-group combined rank from rational evaluation on its complement

Fix a short group I_s, and initially its own distinct t_i and poles with F_s full row rank, avoiding collisions. Its combined kernel is U_s⊗v where v∈V, (F_s⊗id_q) B_*v=0, and v|I_s=0. The last condition is exactly literal diagonal vanishing because U_s supported exactly I_s, all entries there nonzero.

The remaining conditions on the coordinates v_i for i outside I_s are orthogonality to the row evaluations of k+2 scalar rational functions multiplied by each Y column:
    f_0(t)=1, f_1(t)=t,
    f_{a+1}(t)=Σ_{j=1}^P F_s(a,j)/(t-ζ_j), a=1,...,k.
These functions are linearly independent: the distinct simple-pole principal residues force a relation's last k coefficients to give a row relation in F_s, hence zero; remaining affine coefficients zero. The matrix on the r-s0 remaining coordinates has (k+2)q rows.

For this one short group, all t_i outside I_s are free generic node variables independent of its own t_i and poles (other groups' desired rank opens may be imposed afterward). The evaluation vectors of k+2 independent rational functions span C^{k+2} on the line away from their poles; otherwise a nontrivial rational linear combination would vanish identically. Hence evaluations at any number m≤k+2 generic distinct nodes are independent (greedy choice, then a nonzero polynomial minor); any larger number span the full k+2 space.

If r-s0≤(k+2)q, assign complement-label rows Y_i to standard coordinate vectors e_b of C^q, partitioning all r-s0 complement labels into q sets of size≤k+2. This makes the matrix column-block diagonal with each block the evaluations of these functions on its set of t nodes. For generic distinct complement nodes all those columns independent. If r-s0≥(k+2)q, choose q disjoint sets of k+2 complement labels and assign these Y rows to e_b; their square evaluation minor is full row rank. Unselected rows arbitrary. Thus the actual constraint matrix has a nonempty maximal-rank open
    rank = min(r-s0,(k+2)q).
No requirement that this specific sparse Y assignment simultaneously realizes every other desired property: it proves one nonzero matrix minor on the irreducible actual parameter space. For each short group separately this same argument supplies a nonempty open in the same full (t,poles,Y) parameter space (its own nodes need only some valid F_s, others generic). Finite intersection with the ordinary rank, F_s/F_h and B_* injectivity, nonzero primal column, and cross-transfer nonzero opens is nonempty. This is a simultaneous generic result, not assumed unrelated subspace positions.

Therefore the TRUE baseline combined kernel dimension of EVERY short group on one common actual open is
    max(0, r-s0-(k+2)q) = max(0,v-kq-s0)=max(0,Δ-s0).
The combined target dimension of that group is kq+s0, and its domain V has dimension v. Its actual cokernel dimension is max(0,s0-Δ).

## 2. Whole baseline and new exact upper subset

For long groups, F_h invertible and B_* injective imply the combined group map injective, so kernel zero and cokernel dimension Pq+s1-v=w+s1. Thus combined whole baseline kernel and cokernel dimensions are exactly
    N_short=(u-h)·max(0,Δ-s0),
    C_short=(u-h)·max(0,s0-Δ),
    C_long=h·(w+s1).
Their difference agrees with the actual expected room uv-pq-r. Indeed each group's difference is its domain dimension v minus its target size p_g q+|I_g|, and summing gives uv-pq-r. In particular, if Δ≤s0, the combined map M is already injective without any tilt. This proves by the exact conic Gale criterion genuine full tangent span at every such r, with the original scope b,c≤r≤2b,2c, p=k u+h, 0<h<u, kq<v<Pq, and EXTRA inequality
    Δ=v-kq=(k+2)c-(k+1)r ≤ 2k+1.
It is a true upper rank theorem for those integers; the parameter count is indeed superabundant because uv-pq-r=uΔ-hq-r≤u(2k+1)-hq-r=-h(q+2)<0. For r=ceil(3bc/(b+c+1)) satisfying these gates it is the exact critical ceiling, not an overshoot. It does not assert the lower critical rank in those shapes.

If Δ>s0, every short combined map is surjective with kernel dimension Δ-s0, long injective with cokernel w+s1. The genuine cross-transfer formula of the preceding note is now a matrix from (u-h)(Δ-s0) source dimensions to h(w+s1) target dimensions, with no other baseline kernel/cokernel. Their signed difference is the exact room uv-pq-r. A proof that this matrix attains rank min of the two counts would establish the combined Gale criterion through an actual first-order perturbation. That joint rank remains open. In particular the source spaces were not proved generic independent; only their exact actual dimensions are now established, and tied diagonal responses remain part of the target.
