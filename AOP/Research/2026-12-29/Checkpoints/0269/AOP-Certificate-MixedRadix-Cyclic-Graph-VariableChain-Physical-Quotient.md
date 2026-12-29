# Mixed-radix cyclic physical graph quotient with variable A-chain lengths

This is an exact projected radial construction, not an assertion about the whole pure secant tangent rank. It is a supplement to the previous full mixed-radix maximal-degree packet manuscript.

## Theorem and hypotheses

Let W be an actual product of complex vector spaces of ambient dimension M. Select a doubled coordinate subproduct as in the earlier manuscript: one physical factor contains two equal coordinate blocks, and the other selected coordinates give q_0 words in each half. The half words have mixed-radix digit indexing old z=0,...,q_0−1. Choose any integer q with 2≤q≤q_0. Kill all physical coordinate words outside the first q words in each half. The retained words are cyclically reindexed: new z=0,...,q−2 have old indices 1,...,q−1, and new z=q−1 has old index 0. Denote paired retained words by E_z and e_z. Each pair differs in only one physical factor, the paired selector coordinate. The two endpoint words E_0,E_{q−1} differ in only the least nontrivial mixed-radix digit (old 1 versus old 0), hence their linear combination is genuine pure W. Set B=q−1.

Let g≥1 and let A be a complex vector space with basis a_{ν,s}, 0≤ν<g, 0≤s<A_ν, with arbitrary integers A_ν≥1 and n=∑A_ν. Let Γ=γP be a nonzero scalar times any permutation matrix on the g chains, with γ∈C nonzero. Define D on A by
   D a_{ν,s}=a_{ν,s−1} for s≥1,
   D a_{ν,0}=γ a_{Pν,A_{Pν}−1}.
This is a weighted permutation, hence invertible and diagonalizable over C: each disjoint cycle has a characteristic polynomial x^k−c with c≠0 and simple roots, and the direct sum is diagonalizable whether or not different cycles share eigenvalues.

There exist exactly R=(M−1)n−B g independent actual pure W×A radial marks, with quotient
   Q= ⊕_{ν=0}^{g−1} C[x]_{< A_ν+B},
dimension n+H, H=B g. In this quotient the projection of E_z⊗a_{ν,s} is x^{z+s} in chain ν. The actual e_z projection is E_{z+1 mod q} applied to D a_{ν,s}. In particular for z<B, the physical pure label E_z+η e_z with arbitrary η has A-fiber projection
   (1+η)x^{z+s} in chain ν, if s≥1;
   x^z in chain ν + ηγ x^{z+A_{Pν}} in chain Pν, if s=0.
These statements use exactly the same physical W label for all chain coordinates, not independent projected vectors.

## Proof

First place (M−2q)n pure coordinate radial marks, killing every discarded physical word tensored with each actual A basis vector. The retained E/e half-coordinate vector spaces both have dimension q. Let T be cyclic shift on the retained half words, T u_z=u_{z+1 mod q}. It has Fourier eigenbasis v(ω)=∑_{z=0}^{q−1} ω^{-z} u_z, for all q-th roots ω, with eigenvalue ω. Every v(ω) is the projection of an actual half-word pure moment vector in the full selected q_0 words. Indeed the full physical moment vector has coefficient ω^{-old_z}; it is pure because old_z is additive in its mixed-radix digits. After restriction and rotation, multiply by ω to obtain exactly ω^{-new_z} (including old index 0, because ω^q=1). The discarded coordinates stay killed. This proof does not require q to factor into physical coordinate dimensions.

Choose an eigenbasis of D, with D a=δ a. For each ω and each such actual A vector a, place the pure radial mark
   [ e(v_full(ω)) − ωδ E(v_full(ω)) ] ⊗ a,
where v_full is the physical moment vector chosen with the global scalar just described. It is pure: the difference acts only in the paired coordinate block of one physical factor, with the same moment digit vector in all other factors. These qn marks, modulo the killed words, are the graph of T⊗D. They are independent because their e components are a tensor-product basis. The graph quotient identifies e_z⊗a with E_{z+1 mod q}⊗D a, leaving basis E_z⊗a_{ν,s}.

For each chain ν, each s=1,...,A_ν−1, and each z=0,...,B−1, place the actual pure radial mark
   (e_z−E_z) ⊗ a_{ν,s}.
It projects to E_{z+1}⊗a_{ν,s−1}−E_z⊗a_{ν,s}, with no wrap. For each exponent d=z+s, all surviving positions form a chain and every consecutive relation is included. These B(A_ν−1) relations are therefore independent, and their quotient is C[x]_{<A_ν+B} by the exponent map. Different ν have disjoint coordinates. The old radial count is
   (M−2q)n + qn + B∑(A_ν−1)
 = (M−q)n + B(n−g)
 = (M−1)n − B g,
and the quotient dimension is exactly n+B g. This construction uses no unverified genericity.

For any z<B, E_z and e_z differ only in the paired physical factor, so E_z+η e_z is pure. Its projected coefficients follow from the explicit D definition and exponent map. The binomial P(x)=x^B−λ, arbitrary λ∈C, is also realized by the genuine pure E-half label E_B−λ E_0, since the reindexed endpoint words correspond to old digits 0 and 1. Its A-fiber is multiplication by P(x) on each chain polynomial of degree <A_ν. No projection approximation is used.

The construction holds for every n≥g, with no requirement g|n. H is still a multiple of B; this source does not claim arbitrary H when B does not divide H. It does not yet infer the full pure tangent or parent expected dimension, and has no publication priority or Lean assertion.
