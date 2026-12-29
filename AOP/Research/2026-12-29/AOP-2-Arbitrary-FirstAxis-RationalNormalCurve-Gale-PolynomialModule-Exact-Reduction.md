# Arbitrary first dimension: exact rational-normal-curve Gale polynomial module and physical perturbation

30 December 2026 JST. New exact algebraic reduction for genuine three-factor conormals with arbitrary first vector dimension a≥3, extending the a3 conic equations. It gives an exact grouped specialization dimension at any nonnegative rank in stated range; no claim of generic balanced nondefectivity from this specialization alone. In particular does not import the a3 independent extra L constraint without proof at a>3.

Let a≥3 and b,c≤r positive integers. Choose full-row-rank actual matrices A∈Mat(b,r), B∈Mat(c,r) with nonzero columns a_i,b_i. Let X,Y have column spaces ker A, ker B (r×(r-b), r×(r-c)). Fix pairwise distinct t_i, put D=diag(t_i), choose scalar Q_i, and physical first factors
    w_i=(1,t_i,...,t_i^{a-2}, t_i^{a-1}+ε Q_i).
Use algebraic transpose, not complex conjugation. Pull back an actual ambient covector F∈(C^a⊗C^b⊗C^c)* to r×r matrix of degree≤a-1 polynomials F_{ij}(z) in the first-factor dual coefficients, by evaluating its other two axes at a_i,b_j. As in the a3 exact conormal argument, this pullback is a bijection onto coefficient matrices satisfying XᵀF(z)=0, F(z)Y=0 (ordinary quotient A/B). The genuine r tangent annihilator is precisely the further constraints F_{ii}(z)=0 and for i≠j
    F_{ij}(t_i)+ε Q_i [z^{a-1}]F_{ij}=0,
    F_{ij}(t_j)+ε Q_j [z^{a-1}]F_{ij}=0.
This is all physical first/second/third arms (columns span the primal spaces).

## 1. Exact polynomial solution form at each off-diagonal label pair

Put C_{ij}=(Q_j-Q_i)/(t_j-t_i), i≠j (denominator nonzero), with arbitrary diagonal entries. For each offdiag polynomial, subtract its affine interpolation remainder. There is a unique S_{ij}(z) of degree≤a-3 such that
    F_{ij}(z)=(z-t_i)(z-t_j) S_{ij}(z)
             - ε S_top,ij [Q_i+(z-t_i) C_{ij}],
    S_top=[z^{a-3}]S.
Indeed polynomial division by (z-t_i)(z-t_j) identifies the leading coefficient of S with that of F, and the two modified evaluations determine the affine remainder uniquely. Conversely the displayed form satisfies the two physical evaluations and has the correct leading coefficient (the correction degree≤1, a-1≥2). Diagonal constraints correspond to S_{ii}(z)=0; take all S diagonal entries zero. Thus actual conormal space bijective to a polynomial-matrix system on S(z), no relaxation and no additional formal variables.

In matrix form use two equivalent expressions
    F(z)= [(zI-D) S(z)-ε(C⊙S_top)] (zI-D) - ε S_top diag(Q_i),
    F(z)= (zI-D)[S(z)(zI-D)-ε(C⊙S_top)] - ε diag(Q_i) S_top.
Both follow from affine interpolation Q_i+(z-t_i)C_{ij}=Q_j+(z-t_j)C_{ij}. The highest coefficient of F is S_top. Thus XᵀF=0 implies XᵀS_top=0 and then the first expression gives Xᵀ[(zI-D)S(z)-ε(C⊙S_top)]=0 by cancelling invertible diagonal zI-D over the rational function field (equivalently each polynomial entry multiplied by nonzero z-t_i). Similarly right. Conversely these two polynomial equations imply the highest coefficient constraints and then XᵀF=FY=0 using the displayed factorizations.

Hence the EXACT system is
    diag S(z)=0,
    Xᵀ[(zI-D) S(z)-ε(C⊙S_top)]=0,
    [S(z)(zI-D)-ε(C⊙S_top)]Y=0,
    deg S≤a-3.
For a=3 it reduces precisely to the earlier conic equations with constant S and yields the earlier exact additional L=Xᵀ(C⊙S)Y=0 for ε≠0. For a>3, writing S=Σ_{d=0}^{a-3} S_d z^d, the middle recurrence is
    Xᵀ S_top=0, S_top Y=0,
    Xᵀ S_{d-1}=XᵀD S_d, S_{d-1}Y=S_d D Y for 1≤d≤a-3,
    Xᵀ D S_0+ε Xᵀ(C⊙S_top)=0,
    S_0 D Y+ε(C⊙S_top)Y=0.
In particular S_0Y need not vanish at a>3. One must NOT conclude the independent a3 L constraint by multiplying the constant equation as in a3. Any higher-dimensional perturbation argument must retain this whole recurrence or prove a correct augmented restriction.

## 2. Exact grouped rational-normal-curve conormal dimension at ε=0

Partition the r physical labels into b nonempty groups I_i of sizes n_i, and independently into c nonempty groups J_j of sizes m_j (overlap between partitions refers to THE SAME physical labels). Choose actual A,B with kernel X,Y so that ker Xᵀ (A row space) is the direct span of the b indicator vectors on I_i, and ker Yᵀ the direct span of c indicators on J_j. Such A/B have full row rank and every column a nonzero coordinate basis vector. At ε=0 the polynomial module equations are
    Xᵀ (zI-D) S(z)=0,    S(z)(zI-D)Y=0.
For a fixed column within group I_i the first says (z-t_l)S_{l,*}(z) is equal across l∈I_i. This common polynomial is divisible by ∏_{l∈I_i}(z-t_l) since t_l distinct and S polynomial. Hence column restriction equals the vector U_i(z) times a polynomial coefficient, where
    U_i(z)_l=∏_{h∈I_i,h≠l}(z-t_h) for l∈I_i,
zero outside, degree n_i-1 (leading coefficient1 on support). Apply the right equation similarly on each J_j after this factorization (choose one nonzero entry of U_i and cancel in the polynomial domain); get exact block
    S_{I_i,J_j}(z)= U_i(z)|_{I_i} · f_{ij}(z) · V_j(z)|_{J_j}ᵀ,
    V_j(z)_l=∏_{h∈J_j,h≠l}(z-t_h).
The coefficients f_{ij} polynomial by the same divisibility argument. Conversely every such collection satisfies both pencil equations. The degree constraint is exact:
    deg f_{ij} ≤ (a-3)-(n_i-1)-(m_j-1) = a-1-n_i-m_j
unless f=0. No cancellation of top degree per block since all vector leading coefficients1 on support.

Literal diagonal constraints at physical labels are still required. If I_i∩J_j nonempty, pick one common label l. Its polynomial diagonal entry is U_i(z)_l V_j(z)_l f_{ij}(z), so f_{ij}=0 (product nonzero polynomials in integral domain). If intersection empty, there is no diagonal constraint in that block. Therefore the exact genuine conormal dimension of this physical rational-normal-curve specialization is
    Σ_{i,j: I_i∩J_j=∅} max(0,a-n_i-m_j).
This includes arbitrary group sizes, multiple shared labels (only zero f needed), and any r≥b,c with such partitions. It recovers the integer-degree grouped harmonic construction transparently: if all empty blocks have n_i+m_j≥a, conormal zero and true full tangent span; if the displayed sum equals expected room, gives exact rank there. General parameter-count upper bound on dimension always applies, so a specialized larger conormal does NOT imply generic defect.

For generic X,Y one can view the ε=0 equations as intersections of two polynomial kernel modules of actual diagonal pencils Xᵀ(zI-D), (zI-D)Y and impose all their literal diagonal polynomial coefficients. The grouped specialization above provides explicit minimal-degree basis vectors, but no assertion of generic arbitrary module orientations or full diagonal rank made. The perturbation recurrence in §1 is exact and may support arbitrary-a rank improvement beyond grouped/harmonic capacities; its coupled lower coefficients are a genuine additional obstacle absent at a3. No universal AOP closure from this reduction.
