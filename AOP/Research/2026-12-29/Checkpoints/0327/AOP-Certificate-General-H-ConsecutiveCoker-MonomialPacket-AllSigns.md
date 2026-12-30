# Consecutive actual owner-coker monomials remove the quadratic-width packet gate

This strengthens the actual one-owner mixed rank repair in AOP-Certificate-General-H-MultiCoker-Polynomial-Packet-Actual-Repair.md. It keeps the genuine physical polynomial graph and proves a specific cyclic consecutive monomial basis of its owner cokernel. No arbitrary projected tangent or kernel choice is used.

## 1. Exact hypotheses

Let a physical Segre core W have a selected even factor of dimension 2u and remaining nontrivial factors with projective dimensions v_j. Write M=dim W, v=Σv_j≥1, w=2u−1+v, C=w−1 and S=Σ_j(v_1+...+v_j). Use the additive lower weights and actual exponent prefixes of AOP-Certificate-General-H-OwnerGraph-Selected-LowerPrefixes.md.

Choose H>C, h=H−C≥1, q'=H+1=w+h. Impose the following explicit *one appended group* support gate:
- if u=1, h≤S−v;
- if u≥2, h≤S−1.
These imply the selected graph support gate of the earlier source. For u=1 there must be at least two remaining nontrivial factors (otherwise S=v and h>0 impossible).

Let A,B have dimensions n≥1,m≥2. Use one actual own point, inclusive B- and A-fiber counts P,Q with external counts P−1,Q−1. Require P=(M−1)n−H≥1, Q≥1, and signed column excess e defined by
   Pm+Qn+C=Mnm+e.
Put d=m−1, α=Q−1, t0=h+e. When t0>0 put t=min(h,t0), and suppose n≥t. Then the actual mixed span has exact expected rank min(Mnm,Mnm+e). When t0≤0 the same conclusion needs no n≥t gate. This is an actual local lower/perfect/upper theorem at the stated support, not a general pure parent result.

## 2. Actual support and consecutive monomial coker

Use genuine lower exponent prefixes: for 0 the lower base, for 1 through v the individual one-digit neighbor assigned that weight, and for later exponents any actual word of that additive weight.

For u=1 the entire selected group has length v+1+h and its last h coordinates, of exponents v+1 through v+h, are the appended set Z. We choose the first appended word of exponent v+1 to use simultaneously the digit of weight v and the digit of weight 1. They lie in distinct factors because there are at least two lower factors. Thus this word and the preceding word of exponent v differ in exactly one physical digit.

For u≥2 choose group 0 of length v+1, all later groups initially of length 2, and append all h extra lower-prefix coordinates to the LAST group. Its length becomes 2+h≤S+1. Its last h coordinates form Z. Upper digit weights are cumulative preceding group lengths as before. Hence Z is a consecutive cyclic interval of h coordinates in the full selected q'-cycle. There are two distinct adjacent physical endpoint boundaries available: old0/old1 and, for u≥2, base/weight1 in group1; for u=1 instead use oldv/old(v+1). A cyclic choice of start immediately after either boundary makes first and last selected half words differ by a single genuine physical digit. Pure Fourier moments on a cyclically rotated order remain genuine: their coefficients differ from the additive unrotated moment by a common nonzero scalar since τ^{q'}=1.

Take τ=1, so the designated old graph owner polynomial is Pτ(x)=1+x+...+x^H. Identify the normalized selected W tangent polynomial functions with
   V_W=X+SX+(S−I)Y,
of dimension w as proved in the earlier general H source. Here the S in this expression denotes cyclic shift (Sf)(j)=f(j−1), not the lower maximum exponent S above; X is upper-group constant functions and Y additive lower-digit variation functions vanishing at the lower base. V_W contains the constant function 1, i.e. Pτ in polynomial coordinates.

Claim: the h coordinate monomials supported at Z complement V_W in the q'-dimensional coefficient space.

For u=1, write a vector of V_W as c+(S−I)f with f∈Y. If supported only at Z, vanishing at the unappended positions of exponents 1,...,v gives recursively f(j)=j c, since f(0)=0. Thus each individual lower digit variation equals its additive weight times c, and every selected lower word has value its exponent times c by additivity. Vanishing at the unappended position 0 then gives 0=c+f(q'−1)−f(0)=q' c. Hence c=0, all digit coefficients vanish, and our supported vector is zero.

For u≥2 write a vector as g+(S−I)f, with g∈X+SX. In each group its first-boundary value is B_k and its interior constant is A_k, with Σ_k(B_k−A_k)=0. Vanishing at all unappended interior positions of group 0 implies f(j)=j A_0 for 1≤j≤v; hence by additivity at every selected lower word of exponent j, f(j)=j t with t=A_0. Every other group has at least its interior position 1 unappended, so A_k=t. EVERY group boundary is unappended, giving B_k=−(L_prev−1)t, where L_prev is the preceding group length. The relation Σ(B_k−A_k)=0 now reads −q't=0. Thus all A_k,B_k and all lower coefficients vanish. This proves the claimed zero intersection also for u≥2. Dimension w+h=q' gives the entire complement. The proof is cyclic and remains valid after either permitted rotation.

The actual owner graph of the cited source now gives n+H-dimensional Q_poly=C[x]_{<n+H}, P independent genuine old W×A radial marks, and designated owner residual tangent
   T0=Pτ C[x]_{<n} + Aδ V_W,
where Aδ(x)=Σ_{j=0}^{n−1}δ^j x^j and δ>1 is selectable arbitrarily large by choosing the A weighted cyclic matrix weight γ=δ^n. This is equality of spans, as the actual A-arm and W-arm together generate all indicated Pτ multiples. Modulo Pτ, the owner tangent is Aδ times the image of V_W, of dimension C (Pτ itself is its kernel there). The h appended monomials are a complement in C[x]/Pτ by the coefficient proof.

Since x^{q'}=1 in C[x]/Pτ, the limit of δ^{−(n−1)}Aδ modulo Pτ as δ→∞ is the invertible monomial x^{n−1}. Therefore the h monomials with exponents Z+(n−1) cyclically modulo q' are a complement to the limiting owner tangent. The determinant of a basis of the scaled actual tangent concatenated with these monomials has this nonzero limit. Hence the same complement holds at some finite actual δ>1. This proves a basis of actual T0-coker consisting of h cyclically consecutive monomials.

The starting exponent of that cyclic interval depends on the permitted rotation by the same cyclic index shift; the two available rotations are distinct. At most one gives start H=q'−1. Choose the other if needed, so the start c0 is an integer in [0,H−1]. For this rotation and sufficiently large actual δ, the images of
   x^{c0}, x^{c0+1}, ..., x^{c0+h−1}
are an actual coker basis. Exponents may exceed H because reduction modulo Pτ implies x^{q'}=1; they are ordinary polynomials in Q_poly when used below. No assumption that a cyclic shift of an arbitrary projected W vector is physical is needed: each old Fourier moment and each selected half coordinate label has already been realized as genuine physical pure.

## 3. Private quotient, all signs and small-width repair

The old B fibers and the owner's B-direction span the old radial L⊗B, independent by the graph. Quotient it. Keep owner B label b0, with true residual T0⊗b0, and complementary actual B' of dim d=m−1. Place all α external A fibers initially there. Exact count:
   α n=(n+H)d+t0.
If α<d, place them as distinct private labels in α B' slots, independent because multiplication by any nonzero binomial is injective on A polynomials. If α≥d, choose d genuine private labels E_H−z_i E_0 at B' coordinate b_i, distinct nonzero z_i. They are physical pure because the chosen endpoints differ only in one physical digit. They have dn independent columns; quotient by these private columns gives ⊕_i C[x]/(x^H−z_i) of dim L=dH. The remaining s=α−d shared fibers have s n=L+t0.

For t0≤0, choose z_i all d-th roots of unity and consecutive circular starts p_j=j n (j=0,...,s−1). At start p, select genuine W coordinate E_c for c=p mod H and actual B' vector Σ_i z_i^{floor(p/H)} b_i. The column x^a (0≤a<n) has exact quotient rows z_i^{floor((p+a)/H)} x^{(p+a) mod H}. Columns of distinct residues p+a modulo L form a basis in the private quotient: for each residue mod H this is the independent d-point Fourier basis. As s n≤L, all shared columns independent. The owner T0 remains disjoint, so the lower rank is exact (the α<d case likewise). No n restriction.

For t0>0 we have s≥1. We show actual gain t=min(h,t0) by varying a true external A-fiber B label into b0, with three cases.

### Case I: n≤L and n≥t
Choose the roots z_i as the d-th roots of unity. Take circular starts p_j=c0+j n modulo L (the same formula with unreduced p_j is equivalent), genuine W coordinate E_{p_j mod H}, actual B' vector Σ_i z_i^{floor(p_j/H)} b_i. The projected columns are exactly the same circular Fourier basis vectors at positions p_j+a modulo L. The s n=L+t0 consecutive positions cover every basis vector, so the B' packet is full with residual kernel dimension t0 after restoring private rank.

The first t positions c0+r, 0≤r<t, lie in the FIRST shared fiber by n≥t. Their repeated copies at global positions c0+L+r are present since t≤t0, and lie in DISTINCT later fibers from the first since n≤L. For each r take the difference of the first column and its repeated copy. This is an exact relation in the private quotient; restore its unique private-column compensation to obtain a true packet kernel vector. These t relations are independent because their first shared-column components are distinct coordinate vectors.

Move ONLY the first shared actual B label by adding η b0. For each selected kernel relation, its derivative into the owner slot is precisely x^{c0+r} in Q_poly, because the first label W=E_{c0} and its A-column is x^r. No later repeated copy or private compensation moves. These t projections are independent in the actual owner coker by §2.

### Case II: n>L and s=1
Here n=L+t0. Choose distinct nonzero private roots z_i of F(z)=z^d−β with β>0 arbitrarily large. Choose the single shared true W label E_{c0}, B' label Σ_i b_i. Multiplication by x^{c0} induces an invertible map on each private quotient (all z_i≠0). The Chinese remainder theorem for coprime x^H−z_i thus gives full rank onto the simultaneous private quotient, because n>L. For each 0≤r<t take the shared polynomial F(x^H)x^r of degree L+r<n; its shared image is zero there, with a unique private compensation, so these are independent true kernel relations. Moving the sole shared B label gives owner-slot derivative x^{c0+r}F(x^H). After scalar normalization by β^{-1}, its actual coker image tends to −[x^{c0+r}] as β→∞. The latter t are independent; continuity of a nonzero minor gives some finite β>0 with the exact induced rank t. No d≥H−1 interpolation gate is needed.

### Case III: n>L and s≥2
Choose any distinct nonzero private z_i, first two shared true labels identical E_0 and Σ_i b_i. The first shared A-polynomial map alone covers the whole private quotient by CRT because n>L. For every f∈C[x]_{<n}, take the genuine relation of its identical column combination in first minus second shared labels. Moving the first B label to b0 gives exactly f in the owner slot. As n>L≥H, the polynomials 1,...,x^{H−1} span modulo Pτ, hence some h such combinations give independent coker images. Here t0=s n−L>n≥H>h, so t=h as required.

## 4. Exact mixed rank

After quotienting old radial directions, initial rank consists of T0⊗b0 and the full B' packet when t0>0. Its remaining coker is h and true residual kernel t0. In Cases I–III, the actual linear B-label variation has induced kernel→coker rank at least t. Fixed invertible row/column operations isolating the initial matrix rank block give a t×t derivative minor with nonzero leading coefficient in η; hence a genuine expanded rank minor is nonzero for some η≠0. Thus if e<0 all residual kernel columns are independent, while if e≥0 all residual coker directions fill. Restore the independent old radial span to obtain min(Mnm,Mnm+e).

All counts, graph labels, private binomials, shared monomial labels and variation directions are actual physical. This removes the n≥H(H−1)+t and d≥H−1 gates in the earlier general-H packet repair for the explicit support gate and n≥t. The support is not asserted for arbitrary H beyond one appended group, nor is n<t covered here except t0≤0. No inference of an arbitrary owner matrix, whole AOP, or Lean theorem.
