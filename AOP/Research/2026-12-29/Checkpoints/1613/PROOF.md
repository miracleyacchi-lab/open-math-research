# Actual arbitrary-order Hamming-grid marked rank with exact modular slot allocation, q=2,3,4

2027-01-02 JST. New true arbitrary-order marked local oracle, extending four-factor single-d source SHAeaac49b73077945d23341d76b84d73b48d101f43c979b2af0a975e719cbee4dd. Consumes independently accepted actual ordinary+q-axis-radial local ranks in (q,A,B) CP0883, CP0899, CP0848 (q4 source SHAa9ef67852ed56ae7cec30fbfcdf0782bfda074f8052f22136935bcadf4c33fc5). No H3/PAPER or numerical tensor ranks. Independent audit requested. Each extra axis is an actual physical factor; Hamming grid is a real coordinate support decomposition, NEVER a fused Segre factor.

## 1. Exact theorem

Actual dimensions (q,A,B,d_1,...,d_ell), ell>=1, every d_j>=2, q in {2,3,4}, q<=A<=B. t ordinary marks and u>=0 q-axis auxiliary full arms (actual pure labels in ALL other physical factors), no other marked directions. Set
    K=product_j d_j, V=qAB K,
    F0=q+A+B−2,
    gextra=sum_j(d_j−1), F=F0+gextra,
    z=t/K, L=q, U=min(A,floor(qAB/F)).
Assume exact population margin
    L+q−1 <= z <= U−q+1.                (I)
Also assume exact modular unit gate
    gcd(q, F0−ell + sum_{j in S}d_j)=1
          for EVERY subset S of the extra physical axes.    (II)
Then actual generic affine marked tangent rank equals
    min(V,F t+q u)
for EVERY integer u>=0. This is an unconditional mathematical rank under specified arithmetic, actual marked type and local oracle hypotheses, NOT global AOP. If either gate fails, no defect conclusion.

For q=2 or4, one simple (II) case is all extra d_j even and F0−ell odd. For q=3, all extra d_j divisible3 and F0−ell not divisible3 suffice. The exact subset-product form permits other configurations. No restriction on the actual d_j size beyond gates.

## 2. True coordinate grid local ranks

Split each of the ell actual extra factors into its coordinate lines; physical tensor becomes direct sum of q×A×B blocks at cells alpha=(alpha_1,...,alpha_ell) of the Cartesian coordinate grid. Choose t_alpha ordinary marks and u_alpha q-axis pure auxiliary labels supported at cell alpha (all extra factor vectors their physical basis vectors), with totals t,u.

At alpha, the t_alpha own marks supply actual full ordinary tangents in (q,A,B), and u_alpha q-axis marked fibers supply actual q-direction radial tangent components. An ordinary mark at a DIFFERENT cell beta contributes one actual pure q,A,B product in alpha precisely if the two grid cells differ in exactly ONE actual physical factor (its ordinary arm varying that specific factor). If they differ in at least two, no ordinary arm contributes there. If same cell, extra-axis radial part already lies in the own ordinary local tangent and is not double counted. q-axis auxiliary mark has fixed physical extra coordinates so contributes only to its own cell. Each original ordinary arm contains each coordinate of its varying actual factor, thus original full tangent span separates into exactly these local blocks and subspaces.

Let adjacency alpha~beta be this actual Hamming distance 1. If q<=t_alpha<=A, accepted CP0883/0899/0848 exact local marked ranks apply to own full ordinary + marked q-axis aux, giving min(qAB,F0 t_alpha+q u_alpha). All neighbor ordinary pure q,A,B products are freely generic mark variables independent from this own/aux family (different original physical marks), and projected pure products span whole actual local tensor. Thus the additional sum of neighbor t_beta marks extends to exact local rank
    min(qAB,F0 t_alpha + q u_alpha + sum_{beta~alpha}t_beta).
Each such statement is a nonempty rank-open on SAME global actual coordinate-supported label tuple (local own and neighbor input variables independently selectable since distinct marks; those same variables may be used in other local constraints, but independent openness intersections on a single irreducible product handle this). Finite intersection across K cells, original direct blocks and literal arms give a single actual witness for the global sum. No unrelated local labels or independent per-neighbor duplicate labels. If all cell raw rooms have the desired same sign, this sum equals global expected rank. 

## 3. Modular matrix exact invertibility and residue allocation

Let J_j be all-ones d_j by d_j matrix extended to the actual grid by identity on other indices. Hamming adjacency Adj=sum_j(J_j−I) on the grid, precisely the operator summing neighbor ordinary counts once. Let
    M=F0 I+Adj=(F0−ell)I+sum_j J_j.
For every actual count vector b=(t_alpha), preaux room vector
    r=qAB*ones − M b.
Row sums of M are F. Its determinant as an INTEGER matrix is exactly
    product_{S⊂{1,...,ell}} (F0−ell+sum_{j∈S} d_j) ^ (product_{j∉S}(d_j−1)).
Proof: over Q, each J_j diagonalizable with eigenvalue d_j on its all-ones line and zero on its sum-zero subspace of dimension d_j−1. Their tensor-product basis for grid count vectors diagonalizes all J_j simultaneously, giving the indicated eigenvalues and multiplicities. This is determinant identity over integers; we do NOT assume diagonalizable mod q. Thus (II) implies determinant coprime q and invertibility of M mod q by adjugate. In particular F, eigenvalue for S all axes, is a unit mod q.

Global preaux room R0=V−F t. For LOWER case with R=R0−q u>=0, prescribe cell remainder mod q of r as zero on all but one chosen cell, and R0 mod q in that cell (nonnegative representative). Call this vector rho. Solve
    M bbar ≡ −rho (mod q)
uniquely by determinant unit; qAB≡0 makes this exactly the r mod q prescription. Sum equations gives F sum bbar ≡−sum rho≡−R0≡F t (mod q), hence sum bbar ≡t because F unit.

For UPPER case R<=0, prescribe upward padding mod q of −r (nonnegative residues) zero on all but one cell, and (−R0 mod q) on that cell. Call vector psi. Solve
    M bbar ≡ psi (mod q).
Again F sum bbar ≡sum psi≡−R0≡F t, so same total residue.

In either case, (I) ensures every prescribed residue bbar_alpha has smallest representative in [L,L+q−1] <=z, and largest representative in [U−q+1,U] >=z. Their sum minima <=t<=sum maxima and all modulo q summing t. Choose ordinary actual cell populations t_alpha between these bounds and in the prescribed residues, summing t, by filling q-step bounded intervals. Each remains q<=t_alpha<=A. Moreover preaux room r_alpha>=0 because every entry of M is nonnegative and row sum F, so (M b)_alpha<=F U<=qAB. This is conservative but sufficient; no assumption arbitrary residual rank in any cell.

Lower total auxiliary capacity sum floor(r_alpha/q)=(R0−(R0 mod q))/q=floor(R0/q) since all but one remainder zero. If R0−q u>=0, choose nonnegative u_alpha<=floor(r_alpha/q) summing u; then all raw cell rooms nonnegative. Upper total minimum auxiliary sum ceil(r_alpha/q)=(R0+(-R0 mod q))/q=ceil(R0/q); choose u_alpha>=ceil(r_alpha/q) summing u when R<=0. These minima nonnegative, and any surplus added freely, all cell rooms nonpositive. In either case exact same-sign true slot sum from §2 matches universal raw/ambient bound. Thus for ALL u, including perfect equality R=0, actual marked rank as theorem. Lower and upper may use separate label witnesses, which suffice for generic rank. 

A singular M mod q does NOT prove failure of marked expected rank. A possible further conditional consumer (not automatic): for a chosen prescribed sparse remainder or padding vector, solve the mod-q linear system including sum bbar=t as separate congruence, use same interior integer allocation and same-sign argument if possible. No new geometry needed but actual compatibility must be established. This source makes only unit-gate universal claim.

## 4. Use in arbitrary-order ordinary roots

If original largest physical axis is decomposed into q-width slabs, each actual slab receives its own t ordinary labels and the outside original ordinary count u=r−t actual q-axis radial labels of their same all-other-factor pure products. Our theorem now supplies actual expected local marked rank for this new regime with arbitrary number ell of remaining physical axes. Exact same-sign arithmetic or actual mixed interslab repair remains a separate global step; the local result alone is not a complete AOP proof. 
