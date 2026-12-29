# Mixed nonintegral a3 Gale degrees: actual generic subspace realization and bridge-rank reduction

30 December 2026 JST. Exact partial mathematical reduction extending the conic Gale criterion /agent_notes/AOP-2-A3-General-Conic-Gale-Exact-Overlapping-Divided-Difference-Reduction.md. This note computes the generic L-only rank of a specific finite-pole family in terms of an ordinary generic contraction (bridge graph). It does NOT prove the combined diagonal+L matrix maximal, and the contraction itself need not be maximal. No AOP closure asserted from this note.

## 1. Scope and dimensions

Use b,c,r,p,q,u,v from the exact Gale criterion: b,c≤r≤2b,2c, p=r-b, q=r-c, u=2b-r, v=2c-r. Suppose positive integers p,q,u,v and a pole count P≥2 satisfy
    (P-1)u < p < P u,     (P-1)q < v < P q.
Put z=P u-p, w=P q-v, so 0<z<u and 0<w<q. This is the strictly mixed case with both degree ratios in the same adjacent-integer interval. Fix P pairwise distinct poles ζ_j, j=1,...,P. Choose distinct physical t_i disjoint from the poles, and actual values Q_i=Σ_j 1/(t_i-ζ_j). Put D_j=diag(1/(t_i-ζ_j)). As in the integer-degree proof, the actual map L is
    L=-Σ_j A_j⊗B_j,   A_j=Xᵀ D_j U, B_j=Yᵀ D_j V,
where U,V are actual Gale basis matrices. All t_i and ζ_j are shared between A_j and B_j.

## 2. Elementary dominance lemma for rational-normal-curve pure rows

Let E dim e, F dim d+1, C(t) the rational normal curve of degree d in P(F*) (the polynomial evaluation vector in some basis). For 0<h<e consider a generic h-plane K⊂E⊗F. We claim K⊥ is spanned by its rank-one covectors x⊗C(t) with x∈E*, and one can choose exactly e(d+1)-h such rows with distinct t.

Choose a basis of K and regard evaluation at C(t) as an h×e matrix M(t) of degree-d homogeneous polynomials in two coordinates of P¹. For generic K this matrix has full row rank at every t∈P¹. Indeed for fixed t evaluation on coefficient matrices is surjective onto all h×e matrices, and the rank< h locus has codimension e-h+1≥2. In the product of the coefficient space with the 1-dimensional P¹ the bad incidence thus has codimension at least2; its projection has dimension strictly below the full coefficient space (also closed by projectivity). This works on any Grassmann chart because rank is basis-independent.

At each t allowed rows x are the annihilator of row span M(t). If the span of all x⊗C(t) were proper in K⊥, there would be g∈E⊗F outside K whose polynomial row evaluation g(t) vanishes against every such x. Hence g(t) belongs to row span M(t) for every t. Over the rational function field one has g(t)=λ(t) M(t), with unique rational h-vector λ. At each finite t choose a nonzero h-minor of M(t); Cramer's rule in that local chart shows λ regular there. At infinity use the homogeneous local matrix t^{-d} M(t) and row t^{-d} g(t) in the coordinate s=1/t; full rank there gives λ regular also at infinity. A rational function on P¹ regular everywhere is constant. Therefore λ constant and g∈K, contradiction. This is the saturation/degree argument with no assumed module splitting.

Since the union of these rank-one rows spans K⊥, greedily choose independent rows until the dimension e(d+1)-h is reached. The curve parameters can be pairwise distinct and avoid any finite forbidden set: for an allowed row outside the current span, solve the constraints x∈ker M(t) on a local nonzero-minor chart; rationally varying t and keeping the free coefficients fixed preserves nonmembership on a nonempty open. So no finite set of excluded t can prevent the next choice.

This also proves the common-parameter openness assertion needed below. For a chosen basis chart of K and parameter tuple, each evaluation rank h is an open condition, bases for allowed x are rational on charts, and existence of independent rows is equivalent to at least one nonzero determinant coefficient in their free coordinates. Hence it holds on a nonempty Zariski-open subset of the joint K and curve-node parameter space. For generic fixed curve nodes the fiber is nonempty open in K: choose one nonzero polynomial minor/coefficient on a Grassmann chart; the parameter specializations at which it vanishes identically in K are a proper closed set. Thus generic prescribed curve nodes and generic prescribed K can be realized simultaneously; the rows themselves may be chosen afterward.

## 3. Actual X pole-stack kernel can be generic

Use the exact two-pivot X chart, with labels i_a,j_a for each a=1,...,p and free labels k∈Kfree of size u. The concatenation A_*=[A_1 ... A_P] has row a, column (k,j) entry
    x_{k,a}(t_k-t_{i_a})(t_k-t_{j_a})
        /[(t_{i_a}-ζ_j)(t_{j_a}-ζ_j)(t_k-ζ_j)].
This follows directly from the true two-pivot second divided difference formula. Absorb the nonzero first two factors into the freely chosen x entries. The last factor 1/(t_k-ζ_j) is a common invertible diagonal column scaling (same for all rows a). After removing it, each row has the form x_a⊗f_a with
    f_a(j)=1/[(t_{i_a}-ζ_j)(t_{j_a}-ζ_j)].
Let all second pivots t_{j_a} tend to one common scalar s outside the pole and first-pivot sets, and initially keep the first pivots distinct. Up to the same fixed invertible pole-coordinate scaling by 1/(s-ζ_j), the curve in t_{i_a} is (1/(t_{i_a}-ζ_j))_j. Multiplying by the product of the P denominators gives the P polynomials ∏_{l≠j}(t-ζ_l), a basis of degree≤P-1 by evaluation at the poles. Thus precisely a rational normal curve of degree P-1 up to projective linear change.

Apply §2 with e=u,d=P-1,h=z. Since p=P u-z, the row span can be the perpendicular to a generic z-plane, using these p allowed rows at distinct first pivots. Perturb the coalesced second pivot nodes to actual distinct values, disjoint from all first/free nodes and poles. Each evaluation rank z and the row-span determinant condition persist by their nonempty opens (use the rational free-coordinate chart of §2 and continue the coefficients). No claim of actual duplicate physical nodes: coalescence only proves the nonempty rank open. For fixed generic actual t, generic z-plane row annihilator remains attainable by varying x as above, because the nonzero determinant coefficients give a nonempty open in joint (plane,t), hence nonempty plane open for generic t. The removed invertible diagonal column scaling depends on the fixed t but acts by a bijection of the Grassmannian, preserving genericity. Consequently ker A_* is an arbitrary GENERIC z-plane in U-coordinate⊗C^P, with A_* full row rank p. This assertion is for generic planes, not every prescribed nongeneric plane. X always has its required full pivot rank and nonzero actual primal columns.

## 4. Actual Y pole-stack image can be generic on the same t

Consider the entire (P+2)q×r stack
    B_full = [Yᵀ; Yᵀ D; Yᵀ D_1; ...; Yᵀ D_P].
Its i-th column is the pure tensor y_i⊗F(t_i) with
    F(t)=(1,t,1/(t-ζ_1),...,1/(t-ζ_P)).
After multiplying by ∏(t-ζ_j) these P+2 coordinate functions form a basis of all polynomials of degree≤P+1: the numerator polynomials consist of the product, t-times product, and the P separate quotients. Thus F(t) is a rational normal curve of degree P+1 up to an invertible linear change and scalar normalization.

Recall r=v+2q=(P+2)q-w. Apply §2 with e=q,d=P+1,h=w (w<q) to columns, identifying dual spaces if needed. For generic distinct fixed t, the rank-r column span of B_full can be the annihilator of a generic w-plane G in C^q*⊗C^{P+2}*. The y_i are the actual freely chosen rows of Y. The argument is identical independent-row selection, now column selection, and uses precisely one column at each physical t_i. It does not independently choose new t nodes for the Y step.

For common parameters, the X step's nonempty open in t and Y step's nonempty open in t intersect (same fixed distinct poles; irreducible t-space). For such a generic fixed t, X free entries and Y free rows vary independently. The maps to the respective Grassmannians are dominant by §§3–4. Required ordinary ranks and nonzero primal B columns can be imposed simultaneously: these are nonempty open conditions in the ambient Y tuple (e.g. the rank of [Y,DY] from distinct Vandermonde powers, and deletion of any Y row still rank q). The stack dominance remains true after restriction to any such nonempty ambient open, since inverse images of nonempty target opens are nonempty opens on the parameter chart. Thus the actual primal B can be chosen full row rank with all columns nonzero, and dim V=r-2q=v. No rank claim is made by independently choosing physical node values for the two Gale charts.

The restriction of B_full to V=ker Yᵀ∩ker YᵀD is injective (B_full has rank r), and its image in the last P pole slots equals
    Vimage = {h∈C^P⊗C^q : (0,0,h) lies in G⊥}.
It is exactly the annihilator of the projection of G to the pole dual coordinates. For generic G this projection is a generic w-plane in C^P*⊗C^q*: projection rank w generic, and the Grassmann map is dominant since every w-plane in the target has a lift. Consequently Vimage is a generic v-plane in C^P⊗C^q, independent in the sense of simultaneous generic choice from ker A_*.

## 5. Exact remaining bridge contraction rank, and real obstructions

Let K0=ker A_* (dim z), and B_*:V→C^P⊗C^q be the injective stacked pole map with image Vimage. Ignoring the sign, the actual L map factors as id_U⊗B_* followed by the pole contraction A_*⊗id_q. Its kernel identifies with
    (K0⊗C^q) ∩ (C^u⊗Vimage)
inside C^u⊗C^P⊗C^q. Choose a basis inclusion K0:C^z→C^u⊗C^P, with components K_j (u×z), and a surjection T:C^P⊗C^q→C^w with kernel Vimage, components T_j (w×q). Then this intersection is the kernel of
    R = Σ_{j=1}^P K_j⊗T_j : C^z⊗C^q → C^u⊗C^w.
The generic choice of K0,Vimage from actual common t gives exactly generic component maps subject to the inclusion/surjection rank opens; arbitrary generic full-column/full-row matrices represent generic Grassmann planes, and changes of bases do not affect rank R. Thus on a nonempty physical parameter open,
    dim ker L = zq - Rank_gen(R),
    rank L = uv-zq+Rank_gen(R)=pq-uw+Rank_gen(R).
It is precisely the bridge-graph generic contraction rank: take (a,b,a',b',bond)=(z,u,w,q,P) in the notation of Gesmundo–Lysikov–Steffan, *Quantum max-flow in the bridge graph*, primary preprint arXiv:2212.09794v2 (8 July 2026), §1.1, Proposition 2.4, Theorem 1.1, DOI 10.1007/s00031-024-09863-2. The paper gives many cases exactly but states remaining conjectural cases, and explicit non-mincut cases. Source https://arxiv.org/pdf/2212.09794. No blanket full-rank theorem taken from it.

Even the generic abstract R has rank at most min(zq,uw,Pzw): each Kronecker term has rank at most zw. E.g. if z=w=1 and u=q>P, rank R≤P<min(zq,uw). This is a genuine limitation of the P-pole family, not a secant defect. More subtle bridge-graph rank deficits can occur as that primary source details. A larger number of poles changes z,w and invalidates the generic-plane realization argument when z≥u or w≥q; no extrapolation.

Most importantly, the literal diagonal(S) rows of the actual conic criterion still need to be combined with L. Generic bridge rank alone neither proves the required independent diagonal restrictions nor identifies their actual correlations with both Gale choices. No AOP critical closure follows from this note. Future work can use more pole channels or unequal-group physical transfer and a separate diagonal proof. This is an exact arbitrary-size reduction and explicit capacity gate, not numerical evidence or Lean.
