# Mixed binary-axis terminal theorem with common pure-direction budgets

Status: mathematical proof, secondary independent audit PASS. Not Lean verified. This is a mathematical bridge for AOP mixed states, reusing the direct stationary lemma, genuine shared-site Grassmann dominance, and binary all-remainder proof. It does not cover arbitrary directional counts in other modes.

## 1. Statement

Let V be the tensor space of the Segre Y with vector dimensions d_i=n_i+1, n_i≥1, L=Σn_i, M=∏d_i, D=L+2, h=max n_i, e2=1+L+Σ_{i<j}n_i n_j. Form X=P¹×Y. For γ≥0 include γ actual generic directional fibers C²⊗p where p is pure in Y; all other directional counts are zero. Assume h≤L/4, M≥D^4, and t=floor((M−γ)/D)≥e2. In particular γ<M.

Then for every s≥0 the generic span of these γ directional fibers and s genuine full tangents has dimension min(2M,2γ+sD). The proof includes q=L by an actual projection image-dimension argument, not by extending invariant-apex stationarity to a quotient where irreducibility is not justified. A simpler sufficient bound replacing t≥e2 is γ≤M/2: e2<D², D≥6, and floor(M/(2D))≥D³/2−1>D².

## 2. Actual common-line spaces and osculating injection

Let P be γ generic pure Y points and S_P their independent span of dimension γ. Their directional contribution is S_P⊕S_P in the binary slice splitting. Write M−γ=tD+r, 0≤r<D. Let U,Z be actual generic t-tuples of pure Y points. Put S_U=ΣT_{u_i}, S_Z=ΣT_{z_j}, A0=S_U+span Z+S_P, B0=S_Z+span U+S_P.

By stationary growth in the original representation V, t+1 generic tangents are independent: g≥M/(L+1), g−t≥M/[D(D−1)]>D². For u∈U the same lemma gives E2(u)∩S_U=T_u, so S_U+E2(u) has dimension t(L+1)+e2−(L+1). Generic P adds γ independent lines even modulo this space because pure tensors span the ambient and available slack is M−γ−t(L+1)−e2+(L+1)=t+r−e2+L+1≥0. Hence E2(u)/T_u remains injected in V/(S_U+S_P). The generic dimensions of A0 and B0 are exactly γ+tD, by adding γ+t generic pure lines to the independent t tangents until that nominal dimension. All conditions are simultaneous opens on genuine (U,Z,P).

## 3. Actual Grassmann marginal arguments

Assume 1≤r≤L and q=r−1, so q+1≤L. Fix general (U,P). The span map Z to Gr(t,V/(S_U+S_P)) has surjective differential in each actual mark z_j because A0+T_{z_j}=V: the t+1 independent generic tangents and γ+t−1 other generic pure lines give min(M,γ+tD+L)=M. As in the earlier proof these rank conditions hold jointly, with nonempty generic fibers after fixing (U,P). Hence A0^⊥ is a general (q+1)-plane in the dual quotient. Its restriction to the injected E2(u)/T_u is surjective, proving genericity of the genuine mixed quadratic plane at u. At the same u, B0+T_u=V by the symmetric argument, so the first jet B of B0^⊥ is surjective.

For marginal generality of the first-jet kernel, fix general (Z,P,u), varying the remaining t−1 U marks. S_Z+S_P meets T_u in zero by taking t+1 independent tangents first then γ generic simple lines modulo S_Z+T_u; this is possible because M−γ−(t+1)(L+1)=t+r−(L+1)≥0 by t≥e2. Thus T_u/Cu injects into V/(S_Z+S_P+Cu). The span map of t−1 remaining marks to Gr(t−1,V/(S_Z+S_P+Cu)) has onto differential in each component by B0+T_{u_i}=V. Therefore B0^⊥ restricts to a general (q+1)-plane of W^*, giving B's general (L−q−1)-plane kernel. The marginal generic quadratic and linear-kernel conditions are simultaneous as nonempty opens in the same irreducible actual parameter space; the analogous conditions at z∈Z follow by symmetry. No joint independence is assumed.

These are exactly the actual common-point and genericity requirements of the earlier binary all-remainder proof. The ambient Y, original tangent dimensions, allowable mixed quadratic jets, and subsequent quadratic projection/blowup are unchanged by the additional common pure lines S_P. Thus the upper/lower collision and nonrational-fiber arguments and graph comparisons apply for the same r. They yield some actual shared point (e0+e1,p) for which the span rank including the base is 2(M−q)+min(L,2q)=min(2M,2γ+(2t+1)D). The neighboring even grouped ranks with t or t+1 points per slice give expected rank by independent tangents and γ+t or γ+t+1 generic simple lines per slice, simultaneously as before.

## 4. Endpoint r=D−1, q=L: one actual projection forces full rank

This also works for γ=0 and can replace the prior endpoint overshoot argument. Here A0,B0 have codimension L+1. Choose u∈U. B0+T_u consists of t+1 independent tangents and γ+t−1 generic simple lines, hence dim(B0+T_u)=γ+tD+L=M−1. Thus T_u meets B0 in exactly Cu; the genuine linear first jet of B0^⊥ at u is injective W=C^L→C^{L+1}.

Consider the genuine rational map Y to P(V/B0)=P^L, p↦[p mod B0]. Its image closure is irreducible and contains the first-jet hyperplane P^{L−1} by limits along actual product-coordinate paths u+εv. If the closure had dimension≤L−1 it would equal that hyperplane, contradicting nondegeneracy because pure tensors span V and therefore their projected nonzero vectors span V/B0. Hence the closure has dimension L, and this real algebraic projection alone has differential rank L at a generic p over C. This implies the joint projection has rank L at an actual p where both evaluations are nonzero. The odd shared tangent rank including the base is 2(M−L)+L=2M−L=2γ+(2t+1)D, the lower expected rank. The upper grouped rank 2t+2 fills.

At r=0 the grouped rank 2t fills with perfect nominal dimension. At r=1 the grouped spans are each codimension one and an additional p outside both fills by its independent binary-axis variations. For 2≤r≤L−1 use upper/lower collision sectors under h≤L/4 as in the earlier proof; r=L uses the nonbirational quadratic graph comparison with invertible linear jets. All residues are covered. Removing tangents from a maximal subabundant tuple preserves independence modulo the fixed directional base S_P⊕S_P, and adding tangents to a spanning tuple preserves full rank. This proves the stated every-s conclusion.

## 5. Potential AOP use

When splitting a larger mode into a binary block, every full point outside the block contributes precisely one common directional fiber C²⊗p in that block (and any prior directional counts in that mode add to γ). Shared choices across blocks remain simultaneous nonempty opens in the same mark parameter data, as in standard AOP specialization. This is a genuine mixed binary terminal rather than only a pure binary shape theorem. It does not prove that larger axes always have eligible same-sign splits; the arithmetic room-one obstruction remains for such a restricted induction. Arbitrary directional counts in other modes also remain outside this result.
