# Own residual correction: actual three-core off-diagonal reduction, exact equal-gap packets, and unresolved mixed-gap boundary target

30 December 2026 JST. PAPER partial result, no Lean. This addresses own residual D in the arbitrary fractional local theorem. It does NOT complete that all-q theorem for arbitrary central residues/widths. The precise proved subcase is a genuine isolated packet of h≤k own last columns with the SAME t earlier killed A directions, at common small residual e. The polynomial formula for unequal gaps is an exact target only; no general boundary transfer proof yet.

## 1. True local reduction to 3-core packet without inflating own dimensions

Consider k-dimensional middle B, total p=mk+ρ own labels (1≤ρ<k,m≥1,p≤C), generic independent last labels. Let t full own-cycle advances have killed the SAME t-dimensional A space on a chosen packet of h≤k own columns. Suppose

    a−t=m+2,  r'=ρ+m−1≤k−1,  e=k−1−r'=k−ρ−m≥0.

These are the central small-residual equal-advance dimensions (E'=(a−1−t)(k−1)−(p−1)=e). We ask rank of extra AC radial probes supported only on these h own last columns. For this packet's nonempty rank witness work in the actual A quotient of dim m+2 by its common killed directions. Name h selected own marks i=1,...,h, choose their y_i=b_i a subset of B basis. Use k−h of the p−h outside original radial owners as virtual marks x_j⊗b_j for h<j≤k, with generic nonzero x_j in the same 3-core to be specified. These are only outside radial constraints on the chosen last columns, not extra full own tangents there. There remain p−k=(m−1)k+ρ outside original labels.

Kill m−1 entire A residual basis rows AS FOLLOWS: for each, use k−1 outside pure radials with that row as A factor and B factors spanning a hyperplane not containing any b_i (choose sum-coordinate-zero hyperplane). Since own column i already annihilates b_i, these k−1 constraints kill that A row exactly for every i. This uses (m−1)(k−1), not (m−1)k, and creates no redundancy in the row quotient. The remaining r'=ρ+m−1 outside labels have A factor e3 in the 3-dimensional core and B factors spanning a subspace W⊂B of dimension r'. Put Q=W^⊥⊂B*, dimension e+1, and require Q have no identically zero coordinate (so W contains no b_i). All labels are actual pure projected radial marks realized as nonzero originals by lifting factors from the common quotient; choices for one packet need not also be special witnesses for other packets.

On own last column i, B coordinate j≠i must annihilate both x_i and x_j in Acore; coordinate i vanishes from own y_i arm. Choose x_i,x_j pairwise independent and such that their common normal evaluates nonzero at e3. Thus each cell i,j≠i is scalar. Write

    B_ij=T_i(e3,b_j), B_ii=0.

The remaining r' outside radials give exactly row condition B_i∈Q, hence each row B_i belongs to Q∩{coordinate i=0}, dimension e. Actual original generic own residual count is therefore attained, with no inflated deficiency. An additional physical probe (x,z) supported on these h columns gives k equations

    Σ_{i=1}^h z_i B_ij L_ij(x)=0  for j=1,...,k,
    L_ij(x)=normal(x_i,x_j)(x)/normal(x_i,x_j)(e3).

The zero diagonal contributes zero by definition. The full packet unknown dimension is h e. Every rank witness below is a rank-open of the original physical factors (on their common earlier-killed quotient chart). For multiple disjoint packets with their own shared killed directions, per-packet rank opens with supported probes can be intersected in the original freely chosen x,y and cycle-x product, whenever the specified common-killed pattern is physically supplied. This statement does not itself supply a global own advance schedule for arbitrary p mod k.

## 2. Exact polynomial packet for EVEN k and equal gap arithmetic

Suppose k=2D is even, e≥1 and D=e g for a positive integer g. For any h≤k, the packet above has FULL expected generic rank min(h e, q k) with any number q≥0 of additional supported radial probes. If e=0 trivial.

Choose k distinct positive numbers t_i with t_i^g distinct (automatic). Set G_i=t_i^D, γ_i=G_i^-1, and physical 3-core x_i=(γ_i,γ_i t_i,1). Their normalized cross normal evaluates at e3 by the nonzero determinant γ_iγ_j(t_j−t_i). Choose Q as span of k-coordinate polynomial evaluation rows at t_j for

    1,z^g,z^(2g),...,z^(eg)=z^D.

They are independent since t_i^g distinct; constant row ensures no coordinate identically zero. Each row with diagonal zero is uniquely

    B_ij=Σ_{l=1}^e c_(i,l) (t_j^(lg)−t_i^(lg)).

For probe A factor e2, the literal cross ratio is

    L_ij(e2)=(γ_j−γ_i)/(γ_iγ_j(t_j−t_i))
            =(G_i−G_j)/(t_j−t_i).

Hence with actual probe C weights given by a q×h matrix U, the equations on B variables are evaluation of degree ≤2D−1 polynomials in z at all k=t_j:

    Σ_{i,l} U_(t,i) c_(i,l) (G_i−z^D)
          Σ_{v=0}^{lg−1} t_i^(lg−1−v) z^v =0.

At diagonal j=i this expression is zero as required. Since k=2D, evaluation is injective on degree≤2D−1. Therefore each scalar coefficient must vanish separately; polynomial degrees 0..D−1 and D..2D−1 are disjoint. Put T=diag(t_i) on the h physical own labels, and cumulative invertible change of variables

    v_l=Σ_{s≥l} T^(sg) c_s, l=1,...,e.

For each v in the interval I_l=[(l−1)g,lg−1], coefficient equations are precisely

    U T^(-1−v) v_l=0,
    U T^(D−1−v) v_l=0.

So the system DECOUPLES into e blocks on h variables each, every block with 2gq actual equations. Each stacked matrix generically has rank min(h,2gq), simultaneously for all l. Indeed choose U's q rows supported on disjoint groups of at most 2g owner labels (if h≥2gq, each exactly 2g; if h≤2gq distribute h over q such groups, unused rows allowed), entries 1 on each support. Within each group, a square maximal minor is a generalized Vandermonde of distinct integer exponents from the two displayed disjoint exponent intervals, at positive distinct t_i. It is nonzero: after factoring a common monomial, any nonzero real sum of M distinct monomials has at most M−1 positive roots by Descartes' rule (or the elementary induction via dividing smallest power, differentiation and Rolle). For complex coefficients, a nonzero real or imaginary part would give the same root contradiction. Thus all block ranks attain. Their sum is

    e min(h,2gq) = min(h e,k q)

because k=2eg. Actual probe factors are all e2 and C rows U. This proves full expected packet rank. It supplies a real exact own correction for equal-gap packets, not arbitrary k/e or simultaneous mixed-sign partition.

## 3. Unequal-gap exact reduction, cancellation of plain monomial perturb

Keep k=2D, x_i as above, but choose arbitrary increasing exponents 0=d_0<d_1<...<d_e=D instead of equal gaps. The row basis becomes B_ij=Σ_l c_il(t_j^{d_l}−t_i^{d_l}). Same true probe x=e2 yields cumulative variables v_l=Σ_{s≥l} T^{d_s}c_s, and exact independent blocks with exponent interval I_l=[d_(l−1),d_l−1], rank min(h,2q gap_l). If h=k and q=e, mixed signs occur when D/e noninteger. Equal expected dimension cannot be inferred from the separate block minima.

One possible perturb is to add lower monomials t^c to a basis polynomial t^{d_s}. At first order this hits rows of an earlier coefficient interval h0<c with source factor T^(c−d_s−1−h0)(v_s−v_(s+1)). For adjacent balanced gap lengths m0,m0+1, any STRICT prefix of the longer target interval has length≤m0, so those exponents of v_s all already lie in the shorter source moment interval; the proposed source kernel kills them. If the entire target interval is hit, the term is the full target row matrix times a diagonal vector, killed upon projection to target coker. Thus naive single monomial perturb does not produce the desired mixed-gap transfer in this basic uniform probe family. This is a method obstruction, NOT a mixed tangent defect.

## 4. Exact general-A probe boundary equations (new actual target, not yet full rank)

Allow each actual probe row t to use a possibly distinct A factor (a_t,b_t,c_t) in the 3-core and C weights U_(t,i). Write A_d=diag(a_t), B_d=diag(b_t), C_d=diag(c_t), G=T^D. The literal cross numerator becomes

    c_t(t_j−t_i)+a_t(t_i G_j−t_j G_i)+b_t(G_i−G_j)

over t_j−t_i, as follows directly by cross product of (γ_i,γ_i t_i,1). With same polynomial row basis, define v_h=Σ_{l:d_l>h} T^{d_l} c_l for h=0,...,D−1 (piecewise constant v_l). Actual output equations are evaluation of the polynomial

    Σ_{h=0}^{D−1} z^(D+h)(A_d U T−B_d U) T^(−h−1) v_h
    +Σ_{h=0}^{D−1} z^h (B_d U G−C_d U T) T^(−h−1) v_h
    +Σ_{h=0}^{D−1} z^(h+1) (C_d U−A_d U G) T^(−h−1) v_h.

Derivation: expand divided difference Σ_h t_i^{d_l−1−h} z^h, multiply by the displayed true numerator, collect coefficients of G_j=z^D, terms linear in z and constant, then use cumulative v_h. Degree≤2D−1 except polynomial shift degree D, which overlaps first G block coefficient; still within same bound. At k=2D actual evaluation is injective. Put U'=A_d U T−B_d U. Coefficient equations for degrees D+h with h≥1 are U' T^(−h−1)v_h=0. Degree D combines h=0 G term with the h=D−1 shifted polynomial term:

    U' T^(−1) v_0 + (C_d U−A_d U G) T^(−D) v_(D−1)=0.

Degree 0 gives (B_d U G−C_d U T) T^(−1) v_0=0. For 1≤h≤D−1 the degree h equation is

    −U' G T^(−h−1) v_h
      +(C_d U−A_d U G) T^(−h)(v_(h−1)−v_h)=0.

Inside each constant interval boundary term zero. At each h=d_l, the **true boundary coupling** is the last displayed term. For A_d=0 and scalar B_d≠0, the incoming source term C_d U T^(−h) v_prev vanishes on the preceding block's last moment kernel (same exponent), reproducing the cancellation. For nonzero A_d,B_d, especially with genuinely distinct row coefficients C_d, this operator need not be a prescribed source moment; but its projected rank on actual source kernels/target cokernels, and global boundary relay rank including degree0,D end coupling, are NOT proved here. This is the exact next algebraic target. No arbitrary subspace replacements or fictitious independent boundary matrices are allowed.

Remaining parent task: derive actual mixed-gap transfer or another whole own residual completion; handle central arbitrary widths and the leftover own groups with unequal prior advance counts. Previous exterior-only central theorem remains valid independently, but D>0 joint final rank is unresolved outside the already accepted small-remainder/full-plane gates.
