# Perfect one-owner H=C+1 mixed rank by an actual owner graph and one packet-kernel repair

This is a new exact mixed-rank theorem for a near-boundary owner gate that was not covered by the direct H=C owner-slot argument. It uses an explicitly compatible old graph owner and packet, not a generic relative transversality assumption.

## 1. Literal hypotheses

Let W be a physical product with ambient even dimension M, with at least two nontrivial factors. Choose an even physical factor of dimension 2u, and write its coordinate basis as two parallel blocks of size u. The other factors have ambient product dimension d_other≥2 and sum of projective dimensions v=w_other. Thus total sum of projective dimensions w=2u−1+v, C=w−1, full half-word capacity q0=M/2=u d_other. Assume
   q0≥w+1.
Let A dimension n≥1 and B dimension m≥2. Use one genuine own full point, P−1 external B-direction fibers, Q−1 external A-direction fibers, with inclusive counts P,Q positive integers. Assume exact perfect
   Pm+Qn+C=Mnm,
   H=(M−1)n−P=C+1=w.
Thus the old radial quotient has dimension n+H. Put m'=m−1, α=Q−1. The exact arithmetic gives
    α n=(n+H)m'+1.
Consequently s=α−m'>0 satisfies s n=m'H+1. Assume s≥2. Then the actual perfect mixed rank is full. The transpose is identical.

The condition s≥2 ensures the two repeated transformed columns in §4 belong to different actual external A-fibers. We do not claim the s=1 corner by the same perturbation.

## 2. Selected half-word curve with full owner tangent support

Within the parallel half blocks, select q=w+1 half-coordinate words with additive exponent labels 0,...,w. Unlike standard mixed-radix truncation, this selection retains all physical tangent digit directions.

If u≥2, then v≥2: otherwise d_other=2 and q0=2u=w contradicts the assumed q0≥w+1. Enumerate the lower base word and every single-digit lower neighbor, of which there are v. Assign lower digit weights 0 to the base, 1,...,v to the respective neighbors (the weight of a general lower word is the sum of its non-base digit weights). In upper digit 0 select that whole lower star, a group of length L_0=v+1. In each upper digit k=1,...,u−1 select the lower base and neighbor1, giving groups of length2, and in the last upper group also select lower neighbor2. Assign the upper digit weight0 for group0, and L_0+2(k−1) for each k≥1. These additive exponent labels are consecutively 0,...,w, including the appended final exponent w. The total selected count is (v+1)+2(u−1)+1=2u+v=w+1. Each group is a consecutive interval in cyclic order.

If u=1, then w=v+1, and q0=d_other≥v+2 implies at least two nontrivial lower factors. Select the entire lower coordinate star (base and all v single-digit neighbors), assign distinct neighbor weights1,...,v, choosing the weight1 neighbor and the weight v neighbor from different physical factors. Append their simultaneous two-digit variation with additive exponent1+v=w. Again there are q=w+1 selected words, and all lower tangent digit directions are retained. There is just one upper group in this case.

For either case, write the retained exponent order as old0,...,old w, and rotate to new order old1,...,old w,old0. The new two endpoint words differ only in one physical digit (old1 versus old0). Denote them E_z,e_z in the two parallel halves, z=0,...,H=w. For a q-th root τ, the vector v(τ)=∑_{z=0}^H τ^{-z} u_z in the abstract selected half-word space is the projection of a genuine physical pure half moment word: its old exponent coordinates have the common scalar τ times τ^{-old exponent}, because τ^q=1 and the labels were additive physical digit weights. The full moment word, not merely its truncated list, is an actual pure product. Let T be cyclic shift T u_z=u_{z+1 mod q}. The projected moment eigenvectors v(τ) form its basis, with eigenvalue τ.

## 3. Actual old radial graph, quotient and distinguished owner

Choose A basis a_0,...,a_{n−1}. Let D be the weighted cyclic backward shift, D a_s=a_{s−1} for s≥1 and D a_0=γ a_{n−1}, for a fixed real γ>1. It is diagonalizable with simple nonzero eigenvalues δ^n=γ, and eigenvector a(δ)=∑_{s=0}^{n−1} δ^s a_s. First kill every physical coordinate word outside the two selected q-word halves, tensored with the A basis, giving (M−2q)n independent actual pure old marks.

For each pair of eigenvalues τ,δ use the true pure graph radial label
    [e(v_full(τ))−τδ E(v_full(τ))]⊗a(δ).
It is genuine because the paired block difference acts within one physical factor and all other factors are unchanged. These qn marks, after the killed outside coordinates, give the graph e→T⊗D with independent e pivots. For every z=0,...,H−1 and s=1,...,n−1 add actual pure link
    (e_z−E_z)⊗a_s,
whose graph projection is E_{z+1} a_{s−1}−E_z a_s. The links are independent consecutive relations within each equal-exponent chain. As in the earlier cyclic graph source the exact quotient is
    Q_poly=C[x]_{<n+H},   E_z a_s↦x^{z+s}.
The old pure radial count is exactly (M−2q)n+qn+H(n−1)=(M−1)n−H=P. Take one of the genuine graph marks, with any fixed τ,δ, as the designated owner; all other old radial marks are external B fibers.

We verify the actual owner residual base tangent (A and W directions) projects to rank n+C in this SAME explicit quotient. Define
    P_τ(x)=∑_{z=0}^H τ^{-z}x^z,  A_δ(x)=∑_{s=0}^{n−1}δ^s x^s.
The projection of an A variation f at the owner is τ P_τ(x) (D−δ I)f(x), by the graph formula. Thus the A-arm image is exactly P_τ times the (n−1)-dimensional span of the other D eigenspaces.

For the W-arm, fix a(δ). Normalize selected half coordinates by the nonzero moment coefficients τ^{-z}. Cyclic T acts as τ times the cyclic shift S of the normalized functions (S f at position z is f at z−1). Variation of the physical paired factor contributes arbitrary functions of its upper digit in each of the parallel blocks, so its projected W polynomial image, after removing a common nonzero scalar and before multiplying by A_δ, is X+S X, where X is the space of functions constant within each upper group. Variation of the lower factors contributes (S−I)Y, where Y consists of additive lower digit functions with base value0. These have dimension v because all lower one-digit neighbors in upper group0 are selected.

The sum (X+S X)+(S−I)Y has dimension w:
- If u≥2, X∩S X are exactly constants because all consecutive cyclic groups have length at least2 and a shifted group meets its two neighboring original groups. Thus dim(X+S X)=2u−1. A vector in X+S X is constant on every group interior (positions other than its first), with first-boundary value B_k and interior value A_k satisfying ∑(B_k−A_k)=0. This follows by writing it as an upper-group constant function plus the shift of another, so B_k−A_k=y_{k−1}−y_k.
- For a Y function, each short group has values (0,t), with t the lower neighbor1 value, the base group values (0,t,t2,...,t_v), and the appended last group (0,t,t2). If (S−I)Y belongs to X+S X, the interior differences in the base group must all equal its first interior difference −t. Hence t_j=j t, including t2 in the last group. All interiors are −t, and each first-boundary difference B_k−A_k equals the preceding group's last value plus t. Summing gives q t, since the group lengths sum q. The required zero sum forces t=0 and all t_j=0. Thus the intersection with (S−I)Y is zero, and S−I is injective on Y (only constants have zero cyclic difference, and the base value is0). The cyclic rotation of the selected order does not affect these group/boundary arguments.
- If u=1, X consists of constants, and (S−I)Y has zero cyclic sum and is injective on Y because the base value is0. Thus again the intersection is zero, independent of the appended two-digit value.
In either case the dimension is (2u−1)+v=w. The polynomial image contains P_τ itself, from the variation in the E block with the original half moment.

Multiplying this W polynomial image by A_δ gives the true projected W-arm at the owner. The roots of P_τ are τ times the nontrivial q-th roots, all modulus1; |δ|=γ^{1/n}>1, so A_δ has no root there. Hence gcd(A_δ,P_τ)=1. A W polynomial R(x) of degree≤H has A_δ R divisible by P_τ if and only if R is a constant multiple of P_τ. Thus the W-arm image modulo P_τ C[x]_{<n} has dimension w−1=C. Its intersection with that subspace is precisely the line P_τ A_δ, complementary to the projected A-arm because a(δ) is the missing eigenline of D−δ. Consequently the union of both actual arms projects independently to n−1+w=n+C directions. Denote this subspace T0. It contains all P_τ C[x]_{<n}, and because H=C+1 it has codimension one in Q_poly. A nonzero cokernel functional ℓ therefore vanishes on multiples of P_τ, but is nonzero on at least one monomial x^c, 0≤c<H (a quotient basis modulo P_τ by polynomial division).

This exact owner compatibility is the key new point. The usual independent owner tangent rank-open alone would not imply the kernel repair below.

## 4. Exact overfull-one packet and its chosen relation component

Keep all old P radial marks just constructed. Put designated owner B label b_owner a coordinate direction, with complementary B' dimension m'=m−1. In B' place the first m' actual external A-fiber labels privately: at coordinate b_i use W label E_H−z_i E_0 with z_i all distinct m'-th roots of unity. It is genuine pure because the rotated endpoint words differ only in one physical digit. Its projection is multiplication by x^H−z_i, injective on A polynomials of deg<n, so these private columns contribute m'n independent rank.

Quotient the private fibers. The remaining rows are direct copies of C[x]/(x^H−z_i), with row cycle length L=m'H. For any desired integer start p mod L, take c=p modH in [0,H−1], T_p=(p−c)/H using representative 0≤p<L, and the actual monomial E_c W label with B' vector ∑_i z_i^{T_p} b_i. Under the Fourier row basis in the z_i coordinate, its A column x^a lands at the single row p+a modL because x^{c+a} reduces to z_i^{floor((c+a)/H)} x^{(c+a) modH}. This is the same exact Fourier identification as in the earlier packet theorem, no coupling operator needed.

There are s=α−m' shared labels with s n=L+1. Choose c0 in [0,H−1] such that ℓ(x^{c0})≠0, and starts p_j=c0+j n modL for 0≤j<s. Their ordered column coordinates run through L+1 consecutive circular positions. Every row occurs once except the initial row, which occurs twice, at the first column (j=0,a=0) and last column (j=s−1,a=n−1). All columns are units in the transformed quotient. Since s≥2, these repetitions come from distinct shared fibers. Thus the shared packet is full with unique relation first column minus last (and a unique compensation in the already independent private columns when undoing their quotient). In the full projected packet kernel the coefficient of the first shared fiber is exactly its A basis a0, up to overall nonzero normalization; its actual projected W×A component is x^{c0}. The restriction s≥2 avoids conflating first and last coefficients inside one same physical label.

## 5. Actual scalar repair

All old B-radial fibers, including the owner's B derivative, span L_old⊗B independently. After their quotient the projected full owner residual is T0⊗b_owner, independent n+C=n+H−1 dimensions. The just-constructed external packet in B' is full there with exactly one kernel, so the complete projected square perfect system at this specialization has one kernel and one coker, the latter exactly ℓ in the owner slot.

Move ONLY the first shared external A-fiber's B vector to its previous B' vector plus t b_owner, keeping its true W label E_c0 fixed. This is a genuine physical external A-fiber parameter variation; all A columns move together. On the unique kernel the induced first-order missing owner-slot vector is the actual projected component x^{c0}, with ℓ(x^{c0})≠0. Therefore the induced map from the one-dimensional kernel to the one-dimensional coker is nonzero. To justify rank repair explicitly, use fixed invertible row/column bases at t=0 to isolate the rank N−1 identity block; in the resulting square polynomial matrix the bottom-right first-order Schur coefficient is this nonzero scalar, so its determinant has nonzero linear term. It is full rank for some nonzero t. All labels and graph marks in this proof are genuine, and the old radial quotient was fixed throughout. Restoring the old radial span yields the expected full perfect mixed rank.

This proves the theorem under its stated even-core capacity, H=C+1 and s≥2 gates. It is a true relative repair, not merely separate packet and owner rank-opens. It does not extend by assertion to H>C+1, odd or too-small half-product cores, s=1, arbitrary K, or arbitrary pure parent ranks. No Lean validation or publication-priority claim.
