# Independent reconstruction of the disjoint-component transfer

2026-12-07 JST. This is a mathematical audit of the new joint transfer in `Friedland/Research/2026-12-07/disjoint-component-core/PROOF.md`, blob `777db9b002c1699bb7a6da7c90e9f330f6058ab2`, read at commit `34cb28c2c7df8f5ec1212952f7b5f261f2d2b831`. It is not a Lean/kernel certificate. It does not independently reprove the arithmetic bridge, uniform band, or earlier continuous tail used to claim all sufficiently large even axes.

## Status

The new geometric transfer is valid under its disjoint-positive-block condition and its crucial assumption e=0. No concrete gap was found. Unlike the invalid inference from separate pair witnesses in a coupled matrix, the argument constructs a whole component's nonzero minor from disjoint block variables before intersecting the opens for different components.

The geometry works for components of any finite size, with one core label per component. The remote arithmetic uses only components of sizes one and two. The general statement and proof below make explicit which joint independence is actually justified.

## 1. General component theorem

Work over C. Let s>=3, d=s-1, h=d, and let m=d+W with W>=0. Take r=sW+k points, where 1<=k<=min(s,d^2). Let k generic marked rank-one core products span E inside V=C^d tensor C^d. Write

    D=V/E,  A=dim D=d^2-k,
    J_l=image(C^d tensor z_l + y_l tensor C^d in D),
    J=min(A,2d-2).

Generically dim J_l=J for every label l. Partition the s first-factor pairs into k nonempty components C_l, with one core label l assigned to each component. Reorder pairs so the components are consecutive.

Partition the W head coordinates into blocks b of widths B_b>=2. In block b, let every pair have a scalar collision angle theta_ib in {1,2}. Prescribe nonnegative head-owner counts c_ib satisfying

    2 c_ib<=d,
    sum_i c_ib<=k,
    at most one i in each component C_l has c_ib>0.

Define the number of retained scalar evaluations by

    E_ij=sum over b with theta_ib=j of 2 B_b c_ib,
    R_ij=[A-E_ij]_+,                   j=1,2.

Then the generic conormal dimension at r actual rank-one triples is bounded by

    delta <= sum_l [sum_(i in C_l)(R_i1+R_i2)-J]_+ .       (DC)

In particular the right side being zero gives a full actual tangent map. When r is the expected rank and the original format hypotheses hold, it gives the assigned bounded witness by the usual original-Jacobian minor argument.

Empty or zero-positive blocks can be retained without contributing rows. Their widths still consume actual pure points; (DC) does not promise that such unused capacity is efficient.

## 2. Why e=0 matters

In each pair and block, the actual external pure first-factor arms give 2dB equations on 2hB strip unknowns. Here h=d, so this system is square. The repeated-derangement specialization proves that its determinant is a nonzero polynomial. Once solved, there are no remaining pure compatibility equations in that block.

Thus a zero-count pair contributes no retained head equations at all from that block. It still has an actual strip solve, which must ultimately be invertible, but its residual row space need not participate in the component minor.

For e>0, the zero-count member normally has remaining pure compatibility rows. Those could depend on the same block variables as the positive member's scalar rows. The present joint construction does not justify independent families in that setting. The hypothesis e=0 must remain explicit.

## 3. Core ties and strict head ownership are compatible

Index labels by l=0,...,k-1 and pairs by i=0,...,s-1. Put consecutive component intervals in this label order. Define core intercept differences for neighboring pair indices by

    b_(i+1)^core-b_i^core=2l
        if both neighboring pairs lie in component C_l,

    b_(i+1)^core-b_i^core=2l+1
        if the boundary is between C_l and C_(l+1).

At integer label l, all affine lines b_i^core-2il with i in C_l are equal, and all other pair lines are strictly larger. To verify this, compare two lines by summing the neighboring differences. Internal crossings occur at l and the two external component boundaries at l-1/2 and l+1/2. For components larger than two, several consecutive lines cross at the same integer l; the same summation proves the assertion, without needing strictly distinct internal crossing times.

For each head block, use the previously proved strict lower-envelope construction to give intercepts b_ib with the requested ownership counts c_ib. Choose integers C,D_b large enough that

    p_il=C+b_i^core-2il>=0,
    q_ib=D_b+b_i^core-b_ib>max_l p_il.

Take actual mixed first components epsilon^p_il(1,lambda_il), with every lambda_il different from 1 and 2. Take actual pure slopes

    tau_it=theta_ib+epsilon^q_ib kappa_it.

The kappa values are distinct and nonzero within each block; generic choices and the freely chosen offsets avoid actual slope coincidences across blocks. For the head rows,

    p_il-q_ib=C-D_b+b_ib-2il,

so every retained row has its unique strict head owner, exactly as before. After normalizing a core row by the minimum p_il, it retains precisely the pairs in component C_l.

In the scalar bases f_i1=F_i(1,1), f_i2=F_i(1,2), the two coefficients of the retained core direction are 2-lambda_il and lambda_il-1. They are both nonzero. With a single label per component, no stronger genericity of this coefficient vector is needed.

The mixed first-factor radial equations do not involve these amplitudes. They still impose the common quotient E independently in every pair. After the epsilon limit, different components have disjoint conormal columns.

## 4. Actual local scalar evaluations for a positive pair

Fix generic marked factors and fix one component. In a block where its unique positive member is i, use the actual repeated-derangement witness for that pair: own head matrices identity, own tails zero, every external head pair (e_t,e_sigma(t)). Choose d external-label tail pairs U_j,V_j independently on each edge.

The regularized square strip solve is invertible on a nonempty open. If c=c_ib labels are retained, the leading mixed head rows force its two strip covectors to annihilate the corresponding c-dimensional marked-factor spans. In each edge's d-dimensional label space the two interpolation annihilators have dimension c.

Writing U_j=a_j U_j^0 and V_j=b_j V_j^0, the two families of row equations become

    H_V diag(a_j) E^0=0,
    H_U diag(b_j) E^0=0,
    E_j^0=f_i,theta(U_j^0,V_j^0).

Because 2c<=d, choose disjoint sets of c labels for the two annihilator subminors. Scale the complementary a_j or b_j by an auxiliary delta. The resulting row space limits to 2c selected rank-one evaluations per edge, hence 2Bc in the block. All selected U_j^0,V_j^0 are independently variable actual external tail differences in this specialization.

The needed projected-basis minors and strip minors are nonzero polynomial conditions. A desired evaluation-system determinant is also a polynomial condition in the selected tail pairs. Its being nonzero at some freely chosen rank-one evaluation assignment implies it is a nonzero polynomial on the whole block parameter space. Multiplying it by the nonzero basis polynomials still gives a nonzero polynomial. This is the correct use of intersection of opens: no exact coordinate kernel is required to persist after perturbation.

Lift delta to a nonzero value after witnessing the required combined minor. This gives a nonzero rational rank minor using actual heads and tails, not a freely chosen residual Grassmannian point.

## 5. Joint independence inside one component

Fix a component C_l and all its marked core data. Its core rows depend only on that data and the nonzero scalar coefficients. They do not depend on any pure head matrices or tails.

In any block, at most one member of C_l has positive count. Therefore that block contributes scalar rows in only one of the component's scalar coordinate spaces. The remaining component members contribute no retained rows from the block, by Section 2.

Different blocks have independently variable actual head matrices and tails. Consequently every scalar evaluation family required by the component can be chosen independently: for each block use the witness for its own unique positive member. Even when two angles of the same pair are used, they occur in different blocks and have independent variables. This is the joint specialization that was missing from the unrestricted shared-core proposal.

It is harmless if another member's strip determinant vanishes at such a convenient block witness. The component minor uses only the positive member's rational strip expressions in that block; it has no denominator from the zero-count member. After proving that this rational minor is not the zero function, intersect its nonzero locus with the nonzero determinants of every other strip solve. Those determinants are independently known to be nonzero polynomials on the unrestricted actual block parameter space. The common parameter ring is an integral domain, so the intersection is nonempty.

Equivalently one may perform all epsilon limits over the rational function field of the heads and tails first. There the strict head-owner selection deletes every nonowner contribution identically. The retained component matrix has only its positive-member denominators. Its rank witness may then be evaluated at the convenient specialization and lifted back to a point where all original denominators are nonzero. No original matrix at a singular specialization is being claimed as a certificate.

## 6. One-label coupled core rank

For a fixed component, enumerate its scalar coordinates by j=1,...,2|C_l|. Its core row space is

    K_l={(alpha_j v)_j : v in J_l},

with every alpha_j nonzero. In coordinate j the head rows span U_j in D, generated by independently generic rank-one classes. Their residual dimension is R_j=A-dim U_j.

Modulo the scalar row spaces, the core map has kernel

    J_l intersect U_1 intersect ... intersect U_(2|C_l|).

For any fixed subspace T of D, independently generic C rank-one classes span a subspace U with dim(T intersect U)=max(0,dim T+C-A). This follows by choosing classes successively outside the current span in the quotient D/T until saturation, and intersecting the corresponding nonzero minor opens. The family of rank-one classes spans D; it need not parameterize arbitrary Grassmannian subspaces.

Apply this fact successively to the independent scalar families. The kernel has dimension

    [J-sum_j R_j]_+.

Thus the core rank is min(J,sum_j R_j), and the component's remaining conormal dimension is

    [sum_j R_j-J]_+.

Section 5 realizes the independent rank-one families used in this proof by one component's actual block variables. This is not merely an abstract local rank calculation.

## 7. Simultaneous components and the original map

For each component the preceding argument provides a nonzero rational minor of the normalized limiting matrix using all of that component's scalar rows and its one shared core label. These are whole-component minors, not separately counted pair ranks.

The final matrix is block diagonal by components. Every component minor is a nonzero rational function on the same unrestricted actual head/tail parameter space, with the marked factors and slopes in a common generic open. All component rank opens and all strip determinant opens therefore intersect. Taking their product witnesses the desired total rank. The nonzero limiting minor lifts to a nonzero epsilon, where the row scalings and strip eliminations are invertible and all points are actual rank-one triples.

This proves (DC). It also identifies the precise scope: the method supplies a genuine joint shared-label transfer for disjoint positive block supports. It does not prove the same transfer for arbitrary overlapping positive supports in one component, or for e>0 without a further argument.

## 8. Relation to the remote large-even theorem

The remote construction takes h=d, k<s, components of size one or two, at most one positive member of each double per block, and scalar residual totals at most 2H=2d-2 per component. Its hypotheses match (DC), and A>=2H in the claimed range. Thus its newly asserted joint geometric step is supported by the independent reconstruction above.

The assertion that this closes every remaining width for every s>=100 additionally depends on the exact combinatorial packing and the inherited bridge/band/tail statements. This note does not reclassify those as independently re-proved. The full assigned parent, all odd axes, and formal Lean integration remain separate questions.
