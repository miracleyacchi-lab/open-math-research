# Unequal numbers of marks: a sufficient directed-capacity criterion

This extends [the equal-count matching transfer](PROOF.md) to varying counts. It does **not** assert that the criterion is feasible for every H3 format.

Let K_i≥1 be the number of full tangents placed on first-axis slice i, K_i≤min(B,C), and let T≥0 further labels contribute just first-axis arms. Put
```
r=Σ_i K_i+T,     s_j=B−K_j,
F_j=(B−K_j)(C−K_j)−(r−K_j).
```
Assume K_h+K_j≥B for every distinct h,j. Ignore receivers with F_j≤0. Use a simple directed graph of donors i to remaining receivers j (no loops); require
```
Σ_(i→j) K_i ≤ C−K_j,      Hdim_j=Σ_(i→j) K_i(s_j−1).
```
These displayed hypotheses for a receiver with F_j>0 imply s_j≥1. At each donor i set
```
alpha_i = Σ_(i→j) (s_j−1),   e_i = max(0, alpha_i−(K_i−1)).
```
For every donor with e_i>0 designate one of its outgoing edges i→m(i), satisfying e_i≤s_m(i)−1. Several donors may designate the same receiver. Require at each retained receiver j
```
Hdim_j − F_j  ≥  Σ_(i:m(i)=j) K_i e_i .
```
Then the tangents and arms generically span, and if r is the original H3 critical count they give the original fixed integer-grid witnesses. This supplies a coupled criterion with no requirement that a tensor dimension divides r.

**Proof.** The quotient by the span of all r diagonal arm labels and the first-order cross formulas in §1 of the companion proof do not use equal counts. Each donor U_i supplies K_i(K_i−1) ordered crosses, and C_j has dimension max(0,F_j). Use no outgoing transfers to receivers already full. At every retained receiver, the projected incoming Z spaces of dimensions K_i are jointly independent by the first constraint. Projected Y_i spans Y/Y_j by K_i+K_j≥B. Hence the edge targets H_ji split by donor mark u into K_i copies of Y/(Y_j + C y_iu), each dimension s_j−1. With distinct d_it their off-diagonal columns span them.

At the donor, choose the same d_it for all edges before edge scalings. Each mark u has domain Y_i/C y_iu of dimension K_i−1, mapped to the generic collection of quotients across its receivers. For each receiver an arbitrary generic kernel can be realized by extending it to dimension K_j+1 in Y and choosing a K_j-dimensional complement to the line Cy_iu there. Therefore the rank on u is min(alpha_i,K_i−1) generically; the dual cokernel dimension is e_i. For e_i>0 it projects injectively to the designated edge, because the remaining quotients have total dimension alpha_i−(s_m(i)−1)≤K_i−1 and are jointly onto. These ranks involve finitely many nonempty opens in the common factors.

At receiver j, let W sum the distinct incoming projected Z spaces, and take a complement V. Omitting its K_j centers and all incoming labels leaves r−K_j−dim W outside diagonals. Their projection to (Y/Y_j)⊗V is freely generic rank-one, all maximal subsets independent, leaving nullity Hdim_j−F_j≥0. As before the formal edge sum maps onto C_j and its kernel R_j is the image of this outside nullspace in the edge sum. Projecting that nullspace to any prescribed L_j=Σ_(i:m(i)=j) K_i e_i outside coordinates is onto, since at least s_j dim V unselected coordinates remain and span the constraint space.

Scale all designated edges by δ, the other edges by 1. Rescale dual cokernel rows by δ, so the limit depends only on designated edges. For a fixed receiver, choose L_j outside labels, partitioning them into disjoint groups of e_i labels for each (designated i,u). The e_i independent designated forms on Y/Y_j evaluate nonsingularly on generic Y factors of those labels. Indeed all outside group spans surject to Y/Y_j by hypothesis, and those groups' ordered bases can be varied without changing the forms; extra-arm factors are free. This holds simultaneously with generic rank of the outside projection. Set the W coordinate on projected z_iu of that edge to 1 on the selected group and 0 on all others. These assignments use distinct coordinates for different edges and marks at this receiver. This makes the matched block on R_j onto by the preceding nullspace projection. Each receiver proves a nonempty open in the same factors, so all hold together. The limit quotient map R→H/im D is onto, hence so is the first-order transfer, and then the full tangent map. Grid interpolation is the same as in the companion paper. ∎

For constant K and the cyclic q-neighbor graph, alpha=q(s−1), e=q(s−1)−(K−1), one designated edge in/out per vertex, and the inequality is exactly F≤K(K−1). Unequal counts ask a genuine global allocation question; total dimension alone does not give the directed-capacity inequalities.
