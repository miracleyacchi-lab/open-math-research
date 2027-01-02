# Actual last-axis block rank via outside pure sections and projected-tangent Rado

Paper-level new block theorem. It repairs genuine mixed last-coordinate occupancy by treating a group of physical last-coordinate directions as one actual block, and gives perfect examples with rank NEITHER divisible by outer width nor by last width. There is no fictitious generic relative map: generic quotient maps arise from genuinely separate outside ordinary owner pure labels. Uses actual ordinary core lower, general pure-section span (including h=L), and linear Rado. No Lean/numeric ranks. Independent audit required.

## 1. Exact theorem

Let X be an actual Segre core of finitely many nontrivial physical factors, ambient N, affine tangent dimension L+1. Adjoin actual outer width D≥2 and actual last width C. Set J=L+D−1, full affine tangent F=C+J. At ordinary total rank p use artificial **bookkeeping only** of p owners by states l=1,...,D, counts t_l≤N with sum p; this is for local witnesses, their final actual outer vectors need not be coordinates. Let h_l=N−t_l≥0, R=sum h_l=DN−p.

Partition the physical last space into actual direct coordinate subspaces Z_c of widths w_c≥1, Σw_c=C. Assign owner counts n_{l,c}≥0 with Σ_c n_{l,c}=t_l. Put n_c=Σ_l n_{l,c}. For EVERY nonempty-owner block assume

   h̃_{l,c}=h_l+n_{l,c}≤L for every state l,
   n_c≤min_l h̃_{l,c},
   actual core ordinary independence at n_c generic points.
 
Also require R≥J, and all signed block rooms

    w_c R−n_c J

have the common sign of the total DNC−pF=CR−pJ (zero allowed). Empty-owner blocks, if any, require only t_l≤N (already assumed).

Then the ACTUAL full ordinary rank p has expected affine secant dimension min(pF,DNC). No ordinary upper/mixed oracle for core. No claim that the integer block guards automatically hold at every critical rank.

For nonempty block, n_l≤L−h_l is necessary in this provider to realize outside spans as general codim h̃_l pure sections; n_c≤min h̃_l is needed for direct radial subspaces in the quotient. Both are genuine stated assumptions, not ignored in arithmetic.

## 2. Literal last-block decomposition for arbitrary outer vectors

Every ordinary owner i assigned to block c has actual pure label q_i in W=core ambient, actual outer vector a_i∈C^D, actual last vector c_i∈Z_c (not necessarily coordinate within its block). We may choose its true affine tangent frame comprising:
* its L core nonradial directions at its own outer/last vectors;
* its D outer variation vectors q_i⊗outer direction⊗c_i;
* its last variations q_i⊗a_i⊗last direction, omitting the one radial already included in outer variations.

Choose the last-variation complement basis with full coordinate bases in all other blocks, plus complement of c_i in own block. This is always a genuine actual frame, e.g. rationally on a chart of nonzero c_i. Thus the entire ordinary tangent matrix splits DIRECTLY by actual physical last subspace Z_c for EVERY choice of actual core, outer, last vectors: core and outer variations of inside owners stay inside their own block, outside owners only contribute q_i⊗a_i⊗Z_c through their last-axis variations. No factor replacing or fusing elsewhere.

At fixed block of width w=w_c, n=n_c owners, its local raw column count

   (p−n)w + n(L+w+D−1) = p w+n J,

ambient D N w. To prove full local expected rank it suffices a nonempty rank-open on the SAME global actual label/outer/last parameter product. We may specialize OUTSIDE owners' actual outer vectors to their bookkeeping coordinate state b_l just for this one witness; final common tuple need not have those coordinate values. Different blocks' proven local opens will intersect because the physical last decomposition is exact for every tuple.

## 3. Real outside quotient maps, not hypothetical generic projections

Fix one nonempty-owner block. With outside coordinate outer assignments, outside owners in state l contribute on this block S_{l,out}⊗b_l⊗Z_c, with S_{l,out} spanned by its t_l−n_l matrix/core pure labels. We can choose these spans generic of dimension t_l−n_l=N−h̃_l, since its codimension h̃_l is ≤L: a general codim h̃_l linear section of the ACTUAL Segre core is reduced and spans its defining subspace, so select t_l−n_l actual pure points forming a basis.

This pure realization is the same actual section fact as transposed theorem source 823277... §2 (includes h̃_l=L zero-dimensional section). Explicitly: successive general base-free hyperplanes smooth complete intersection of expected dimension, exact Koszul resolution of ideal twisted O(1,...,1), negative twists O(−j,...,−j) have no cohomology below top L by projective-factor cohomology/Kunneth. For ideal section resolution, all negative terms lie in degrees −(r−1) with 2≤r≤h̃_l≤L, no contribution to H^0 or kernel of global generators beyond them; global linear forms vanishing on the reduced section exactly the defining forms. Hence actual pure section spans its literal kernel. No need connectedness if h̃_l=L. (The case h̃_l=0 not arises in a nonempty block since n≤h̃_l and n≥1.)

Thus all outside block radial columns independent, local outside rank (p−n)w, and the remaining quotient has form

   V⊗Z_c,   V=⊕_{l=1}^D V_l,  V_l=W/S_{l,out}, dim V_l=h̃_l.

Generic quotient maps π_l:W→V_l may be used in a NONEMPTY WITNESS and then realized by actual pure outside labels independently, because outside labels of different states disjoint, and inside labels fixed independently. We do not assume a fixed existing outside span is arbitrary.

Choose n inside true core-pure labels q_i with direct actual affine tangent spaces T_i (dim L+1), using actual ordinary lower at n. Fix q_i plus L matrix/core nonradial basis directions for each. All n(L+1) such frame vectors independent. Hence generic quotient maps π_l can prescribe arbitrary generic images of these frames: their restrictions to the direct sum are unconstrained, can extend to W, full-rank π_l on a nonempty open. More explicitly a generic assignment on the direct sum has rank min(n(L+1),h̃_l), hence can extend surjectively (ambient N≥h̃_l). All necessary rank witnesses below are opens in these image assignments; intersect generic full-rank quotient-map open and generic-kernel pure-realization open to obtain actual outside labels. Inside outer vectors a_i choose generic all entries nonzero; then images of the L nonradial frame directions in V, scaled per-state by a_{i,l}, are arbitrary generic vectors of V, independently of the radial quotient images q_i.

Write r_{i,l}=π_l(q_i). Because n≤min_l h̃_l, the r_{i,l} are generically independent in each state l (another open on arbitrary images of the direct true frames). We now prove expected rank of the local inside columns in this true quotient.

## 4. Exact radial, outer, last span and genuine residual core-column spaces

Inside quotient V⊗Z (w-dimensional Z), owner i radial/outer/last columns comprise

   P_i⊗C c_i  +  C d_i⊗Z,
   P_i=⊕_{l=1}^D C r_{i,l} (dim D),
   d_i=(a_{i,l} r_{i,l})_{l=1}^D ∈P_i nonzero.

(Outer variations give the first term, last variations the second, common one radial.) Their rank D+w−1. The P_i are direct for different owners because each state's r_{i,l} independent. Choose any complement V_free to their sum, dim B=Σ h̃_l−D n=R+n−D n≥0. Quotient by all these exact radial-related columns decomposes as

   (V_free⊗Z) ⊕ ⊕_{i=1}^n (P_i/C d_i)⊗(Z/C c_i).

Indeed each owner block tensor quotient by P_i⊗c_i+C d_i⊗Z is precisely that tensor quotient, dim (D−1)(w−1). Total coker dimension

   Q0=B w+n(D−1)(w−1)
      =(R+n)w−n(D+w−1).

The remaining L actual core nonradial columns per owner i project to arbitrary generic vectors of the specified subspace E_i = image of V⊗C c_i in this quotient. This is physically realizable because the L core frame images are independently arbitrary at each π_l, scaled by nonzero a_{i,l}, as justified in §3, even after fixing any radial r_{i,l}. No arbitrary Hom between already-fixed source/target kernels.

Choose the actual inside c_i∈Z generically, any subset of ≤w linearly independent. For any subset I of m owners, compute the exact dimension of sum E_i using above direct coker decomposition:
* free part dimension B min(m,w);
* in owner-j radial block the dimension is (D−1) times dimension of span of projected c_i mod c_j, i∈I. This is min(m−1,w−1) for j∈I and min(m,w−1) for j∉I by generic last vectors.

Hence for 1≤m<w,

   dim Σ_{i∈I} E_i
    = B m + (D−1)[m(m−1)+(n−m)m]
    = m[B+(D−1)(n−1)]
    = m(R−D+1).

For m≥w the sum fills the entire quotient Q0 (all free and radial summands). If w=1 every nonempty m is in the latter case; no exception. The empty subset has dimension zero. This exact subspace-rank formula is independent of other component data.

Since R≥J=L+D−1, we have R−D+1≥L. Therefore for any subset of the actual remaining L copies per owner (support of m owners, total at most mL), the sum of allowable residual subspaces has dimension ≥ min(number of copies,Q0). The linear Rado independent-representative theorem (for repeated copies as well) implies generic choices of those actual L residual vectors reach rank min(nL,Q0): if nL≤Q0 use all copies, otherwise select any Q0 copies and use the same bound for every subfamily, yielding independent selection spanning quotient. Because arbitrary residual projected vectors are realizable by the true core basis images, this is a genuine nonempty rank-open on inside projected frame choices, not an assumption their tangent vectors are independent arbitrary maps. Intersect with generic quotient-map conditions and realize actual outside labels as in §3. Then the inside tangent rank in quotient is

   n(D+w−1)+min(nL,Q0)
     = min(n(L+w+D−1),(R+n)w).

Adding back outside radial rank (p−n)w gives exactly min(p w+n J,D N w), the desired actual local rank.

If n=0, the coordinate-state outside witness itself gives rank p w (all pure radial labels independent inside each state up to t_l≤N, and distinct states direct), maximal as claimed. No projected rank requirement there.

## 5. Common actual opens and global rank

All local maximal-rank witnesses just constructed use one actual physical last decomposition, all actual pure factor label parameters, and all ordinary owners' true outer vectors (coordinate only for outside in a particular witness). Each rank condition is a nonempty open on the SAME irreducible product of actual owner core labels × actual last-block vectors × actual outer vectors, using genuine tangent frame charts. Intersect over finitely many components. Their tangent columns always split exactly by the actual physical last blocks, regardless of whether outer vectors later remain coordinate. Thus simultaneous local ranks add. If all w_c R−n_c J have common sign, sum minima = min(pF,DNC), proving theorem.

This truly permits mixed original outer-state/last-coordinate room signs WITHIN a block, as long as its crude outside-span/ordinary-lower/row-capacity guards and block aggregate sign hold. It does not assume a general mixed marked oracle for an arbitrary merged axis.

## 6. Explicit nonuniform and nonmultiple perfect all-rank family

Fix ANY integer minimum q≥2 and ANY integer K0≥max(32,4q). Use base K0 actual core factors of width q and one extra actual core factor A chosen as follows. Put n0=2q−1 (odd). Choose A=n0 m for m∈{1,2,3,4}, with

   J= L+q−1 = (K0+1)(q−1)+A−1 even,
   J/2 not congruent to 0 modulo q,

where N=q^{K0} A, L=K0(q−1)+A−1. Such m exists: choose m=1 or 2 to obtain even parity because n0 odd; also m+2 preserves even J and changes J/2 by n0≡−1 mod q, so at least one yields nonzero quotient residue. A≥q, A<8q. Put

   D=q,   w=2,   C=2q N/(2q−1)−J,
   B0=C/2,   p=n0 B0.

These are genuine integers: N divisible n0, J even, C positive even (N enormous). Perfect equality pF=qNC holds since C+J=2qN/n0. Also p/C=n0/2 is NOT integer, and p mod D = −n0 J/2 ≡ J/2 mod q≠0. So neither a uniform single-coordinate occupancy nor previous multiple-D condition holds. Allow choosing actual outer q and all core factors minimum≥q, full min exactly q, actual factor count K0+3.

Partition last factor into B0 actual two-dimensional blocks. In each block assign n0=2q−1 owners for bookkeeping: each of q states two except one state one; cycle the deficient state over successive blocks. Thus t_l balanced (floor or ceil p/q). Their h_l are floor/ceil of mean

   b=N−p/q=n0 J/(2q)=(1−1/(2q))(L+q−1).

Check guards. L≥2q²+q+1: for q≥3 from K0≥4q and A≥2q−1, since L≥4q²−2q−2; for q=2 from K0≥32. Therefore b≤L−2, exactly by rearranging (L+q−1)≥2q(q+1). So every h_l+n_{l,c}≤L (n_l,c≤2). Also h_l≥floor b≥2q−1=n0 (e.g. b≥(3/4)L, L lower bound). Hence n0≤min_l h̃_l,c. All counts t_l=N−h_l legitimate positive and ≤N. Each outside count t_l−n_l,c nonnegative since N huge. R=n0 J/2≥J. Each block signed room wR−n0 J=0 exactly.

Core actual ordinary lower at n0 by the literal distance-three coordinate code: radius-two actual Hamming ball size B2≤(L+1)^2≤((K0+9)q)^2, choose centers greedily deleting radius-two words. Since N=q^{K0} A≥q^{K0+1} and q^{K0−2}≥2(K0+9)^2 for q≥2,K0≥32, N≥2q B2≥n0 B2. Thus at least n0 centers with pairwise distance≥3, disjoint actual radius-one affine tangent supports; true ordinary independence at n0. All numerical guards hold.

The actual theorem applies to perfect p and every block, giving every ordinary rank by deletion/append. There are arbitrary global minima and arbitrarily many physical factors, with a genuinely mixed two-coordinate block and perfect rank not covered by the uniform occupancy or multiple-D criterion. We do not claim prior other special-case overlap impossible. Usual cubic dimension guard also not enough here: C=2qN/(2q−1)−J>N for sufficiently large K0≥32 (N/(2q−1)>J), so Q/F³≤qN/C²<q/N→0.

The displayed block guards are substantive; not all critical ranks/ordinary formats admit such partition. This source gives a genuine new exact tool for small mixed physical blocks, no blanket arbitrary nonperfect AOP conclusion.
