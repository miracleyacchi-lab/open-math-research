# Free actual owner polynomial by weighted pure links: general H, all mixed signs at n≥t

This strengthens the designated-owner graph and all-sign packet repair. Unlike the consecutive-coker argument with all extra support in one group, it works for EVERY additive selected lower-prefix support. It makes the owner A polynomial freely selectable by changing the actual coefficients of the pure graph links, not by assuming a free projected tangent.

## 1. Exact statement

Let W be a physical Segre core with a chosen even factor of dimension 2u and at least one other nontrivial factor. Let M=dim W, v_j the remaining projective factor dimensions, v=Σv_j≥1, w=2u−1+v, C=w−1, and S=Σ_j(v_1+...+v_j). Use the genuine additive exponent prefix selection of AOP-Certificate-General-H-OwnerGraph-Selected-LowerPrefixes.md. Choose an integer
   C<H≤u(S+1)−1.
Set h=H−C, q'=H+1. For A,B dimensions n≥1,m≥2 use one true own point, P−1 external B-direction fibers, Q−1 external A-direction fibers, with integer P,Q≥1 and P=(M−1)n−H. Define signed expected column excess e by
   Pm+Qn+C=Mnm+e.
Put d=m−1, α=Q−1, t0=h+e. If t0>0 assume n≥t=min(h,t0). If t0≤0 no additional n gate. Then the actual mixed rank is exactly min(Mnm,Mnm+e). The transpose is identical under its literal hypotheses.

No one-appended-group gate and no quadratic width condition remains. We do not claim n<t or support beyond the additive selection here, nor arbitrary multi-owner or global pure closure.

## 2. Actual graph and weighted independent links

Choose any additive groups with lengths L_0≥v+1, L_k≥2 for k>0, all ≤S+1, whose sum is q' as in the cited source. Rotate the consecutive selected exponent order by one (old1,...,oldH,old0), giving true endpoint half-coordinate words E_0,E_H that differ in exactly one physical digit. Let e_z be the parallel word in the paired factor's other half. The selected pure moment vectors v(τ), for q'-th roots τ, are the eigenbasis of abstract T cyclic shift with eigenvalue τ, and originate from the full genuine pure moment product. This is the same physical construction as in the cited source.

Choose A basis a_0,...,a_{n−1} and weighted cyclic backward shift D, with D a_s=a_{s−1} for s≥1 and D a_0=γ a_{n−1}, γ>1. Its simple eigenbasis is a(δ)=Σ_{s=0}^{n−1}δ^s a_s, δ^n=γ. Kill every outside physical word tensored with A's basis, then take the genuine graph radial marks [e(v_full(τ))−τδ E(v_full(τ))]⊗a(δ) for all eigenpairs. After outside and graph quotients, e_z a_s maps through T⊗D, with each E_z a_s still a basis vector. So far this is exactly the prior actual graph.

Now freely choose nonzero scalars g_0,...,g_{n−1}. For every z=0,...,H−1 and s=1,...,n−1 replace the earlier unit link by the actual pure mark
   (e_z−(g_{s−1}/g_s) E_z)⊗a_s.
It is genuine since the two half words differ only in the paired physical factor. Its graph projection is E_{z+1} a_{s−1}−(g_{s−1}/g_s) E_z a_s. Along each fixed total exponent z+s, these are exactly independent successive relations on a chain (all coefficients nonzero). The quotient therefore has the explicit isomorphism
   Q_poly=C[x]_{<n+H},    E_z a_s ↦ g_s x^{z+s}.
Every relation vanishes under this map, each exponent chain reduces to one dimension and every exponent 0,...,n+H−1 occurs. Thus rank and quotient are exact. The total old radial count remains (M−2q')n+q'n+H(n−1)=(M−1)n−H=P.

Designate the one graph mark with τ=1 and δ=γ^{1/n}>1 as true own point (the others are external B fibers). Write
   Pτ(x)=1+x+...+x^H,    A_g(x)=Σ_{s=0}^{n−1}g_s δ^s x^s.
The actual projected A-arm is Pτ times the weighted coordinate isomorphism a_s↦g_s x^s applied to im(D−δ I). It has rank n−1, and A_g is the complementary missing eigenline under that isomorphism. Indeed im(D−δ I) is the span of every other D eigenspace.

For the actual W-arm exactly the same normalized selected polynomial function argument holds as in the earlier larger H source: V_W=X+shift(X)+(shift−I)Y has dimension w and contains Pτ. Here X is upper-group constant functions, Y additive lower digit variations vanishing at lower base. Their rank proof uses the base group containing every individual lower digit direction, additive weights, and the sum of group lengths q'; it is unaffected by the g_s scalars, which belong only to A. Multiplying these genuine W polynomials by A_g gives precisely the projected W-arm. This formula follows directly by mapping E_z a_s↦g_s x^{z+s} term by term. 

We can choose A_g to be ANY polynomial of degree<n with every coefficient nonzero, by setting g_s equal to its coefficient divided by δ^s. Thus A_g is freely selectable on that open subset. We also impose gcd(A_g,Pτ)=1, a nonempty open condition. Then the W-arm intersects Pτ C[x]_{<n} in precisely the line Pτ A_g, complementary to the projected A-arm. Hence the true owner residual tangent is
   T0=Pτ C[x]_{<n}+A_g V_W,
of dimension n+C. Its cokernel of dimension h is identified with C[x]/(Pτ,A_g V_W) in the vector-space sense: first take polynomial remainder modulo Pτ, then quotient by the subspace which is the image of A_g V_W. No algebra ideal generated by V_W is intended.

Crucially the directional packet stays literal: the column corresponding to A basis vector a_s for true half-coordinate E_z maps to g_s x^{z+s}. Normalize each external A-fiber column by g_s^{-1}, a fixed invertible column scaling. Then every private binomial and every shared W coordinate has exactly the unweighted polynomial packet columns of the previous proofs. The same scaling is used before and after a genuine B label movement.

## 3. Free A polynomial selects consecutive t independent owner-coker monomials

Let t0>0 and t=min(h,t0), so 1≤t≤h and n≥t. Work in ℚ[x]/Pτ identified with H-dimensional root-evaluation space over ℚ, with H distinct nonzero roots λ (the nontrivial q'-th roots). Let V be the image of V_W there, dimension w−1=C. The residues of 1,x,...,x^{H−1} are a basis, so choose c0∈[0,H−1] such that x^{c0} is not in V. A C-column basis of V together with x^{c0} has rank C+1. Select C+1 root-evaluation rows I witnessing a nonzero minor of this augmented matrix.

Select t−1 distinct roots Z from the complement of I. This is possible because H−(C+1)=h−1≥t−1. Specialize
   A_0(x)=∏_{λ∈Z}(x−λ),
of degree t−1<n (A_0=1 if t=1). Consider the concatenated matrix with C columns A_0 V and t columns
   U=(x^{c0}, x^{c0+1}, ..., x^{c0+t−1})
in root-evaluation coordinates. We prove its rank is C+t, even though this specialization A_0 may vanish at roots.

In any relation among these columns, the contribution from U is x^{c0} f(x), deg f<t. Evaluation at Z gives f(λ)=0 there, since λ≠0 and A_0(λ)=0. Consequently f is a scalar multiple b A_0 (including zero), because the t−1 distinct roots prescribe divisibility and the degree bound. At every row in I the value A_0 is nonzero. Divide the relation by A_0 there to obtain a linear combination of the chosen C basis columns of V plus b x^{c0}. Independence on I forces all these coefficients, including b, to vanish. Thus the original relation is zero.

It follows that a C+t minor is a nonzero polynomial in the coefficients of a variable polynomial A of degree<n, witnessed by A=A_0. Its nonzero locus is a nonempty Zariski open. The conditions that every coefficient of A is nonzero and that A(λ)≠0 for every Pτ root are also nonempty opens in the same irreducible affine coefficient space. Their intersection is nonempty. Choose A_g there and realize it by the actual weighted links of §2. The actual owner tangent has the just-proved rank n+C, and the t residue classes of consecutive monomials x^{c0+r}, 0≤r<t, are independent in the actual owner coker (precisely because the concatenated rank is C+t). This argument only requires n≥t, not n≥H, and does not require a special shape of the appended coordinate set Z from the earlier monomial-complement proof.

All choices at the possibly singular A_0 were used ONLY to establish a nonzero coefficient minor. Actual links always have nonzero g_s, and actual owner has coprime A_g and Pτ.

## 4. Actual packet for both signs

As before quotient the P old B radials (including the owner's B arm), choose owner's B label b0, and B' complementary dimension d=m−1. Keep all α external A fibers at first in B'. Exact count α n=(n+H)d+t0. If t0≤0 use arbitrary coprime A_g with nonzero coefficients, no §3 required. When α<d, place α independently supported private fibers. When α≥d, take d actual private labels E_H−z_i E_0 at B' basis direction b_i, all z_i distinct nonzero. They are genuine pure by the rotated endpoint adjacency. Their normalized projected rank is dn and their quotient is ⊕_i C[x]/(x^H−z_i) of dimension L=dH. The remaining s=α−d shared fibers have s n=L+t0.

For t0≤0 and α≥d, choose z_i all d-th roots of unity, the shared starts p_j=j n, genuine monomial E_{p_j mod H}, B' vector Σ_i z_i^{floor(p_j/H)} b_i. Its normalized A column x^a (0≤a<n) projects to z_i^{floor((p_j+a)/H)} x^{(p_j+a) mod H}. Thus the s n consecutive positions are independent Fourier basis columns modulo the private quotient, as s n≤L. This proves exact lower rank with owner left disjoint. The α<d case was already independent.

Suppose t0>0.

Case I, n≤L: take private roots z_i to be all d-th roots of unity and shared starts p_j=c0+j n (reduce modulo L or not, equivalently). As above, columns become circular Fourier basis positions p_j+a modulo L. The L+t0 consecutive positions fill the quotient. Since n≥t, the first t positions lie in the first shared fiber. Their repeated copies at offsets L lie in later fibers (because n≤L) and are all present. Their normalized column differences give t independent relations, each restoring a unique compensation in the independent private columns. Move ONLY the first actual shared B label toward η b0. The induced derivatives of these t genuine relations in the owner slot are x^{c0+r}, 0≤r<t, since the other shared copies and private compensations do not move. §3 gives exact coker rank t.

Case II, n>L and s=1: n=L+t0. Choose private roots of F(z)=z^d−β, β>0 to be chosen large. The one true shared label E_{c0} with B' vector Σ_i b_i maps A polys onto the simultaneous private quotient by CRT, because multiplication by x^{c0} is invertible in every private ring and n>L. For r=0,...,t−1 use normalized shared kernel polynomial F(x^H)x^r of deg<L+t≤n, restoring unique private compensation. Moving the shared B label into b0 gives derivative x^{c0+r}F(x^H); after division by β its exact coker image tends to −[x^{c0+r}]. The t classes independent by §3 give a nonzero limiting minor, hence a nonzero minor at some finite β>0. Thus induced rank t. No d interpolation gate.

Case III, n>L and s≥2: use first two shared labels identical (E_0,Σ_i b_i) and first alone fills the private quotient by CRT. Their difference for any normalized A polynomial f gives true kernel, and moving first B label yields exactly f in owner slot. Since n>L≥H, these derivatives span all of C[x]/Pτ and give full owner coker h; t0≥2n−L>n≥H implies t=h.

## 5. Exact rank and scope

When t0>0 the initial projected system is full on B', with owner slot T0 of coker h and packet kernel dimension t0. The indicated true B-label motion gives induced kernel→coker rank ≥t. Fixed invertible rank-block row/column operations at η=0 show a corresponding expanded rank minor has nonzero coefficient at η^t, the standard first-order rank increase lemma. Thus for e<0 the remaining kernel is exhausted, for e≥0 the owner slot filled, exactly as required. Restoring Pm independent old radial dimensions gives min(Mnm,Mnm+e).

This is a genuine physical mixed theorem, including all signs, for ANY H in the additive lower-prefix support and n≥min(h,h+e) when h+e>0. Its τ, δ choices, link weights, old graph marks, private binomials, shared monomials and rank motions are all actual. It supersedes the narrower one-appended-group gate where applicable; the earlier source remains an independent alternative. Small n<t cases (except t0≤0), odd cores, H outside additive support, and general global pure rank remain distinct. No Lean or publication-priority claim.
