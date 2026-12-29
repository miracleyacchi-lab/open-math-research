# Odd shared-point repair by local Hessian and cubic/radial rank

This extends the algebraic common-site repair from the rank-14 proof. It gives an exact criterion at one base mark and demonstrates it in three concrete configurations, two at room one. It is not a proof of universal odd mixed transversality for q>1.

## 1. Setting and local criterion

Let Y be any Segre product of vector dimensions d_i, with affine ambient V of dimension M=∏d_i, projective dimension L=Σ(d_i−1). Put D=L+2. For X=P¹×Y and r=2t+1, choose t actual pure points U and t actual pure points V' of Y. Set
`A0=Σ_{u∈U}T_u + span(V')`,
`B0=Σ_{v∈V'}T_v + span(U)`.
Assume both have the exact nominal unsaturated dimension tD≤M−1. Write q=M−tD−1≥0 and pick bases of the (q+1)-dimensional annihilators as coefficient functions a_0,...,a_q and b_0,...,b_q in an affine product chart. If q=0, there is no remaining quotient obligation after adding the line of a generic extra pure point. Assume q≥1 below.

For an extra point p at mark e0+e1, the tangent rank equals
`dim(A0+Kp)+dim(B0+Kp)+rank(T_p/Kp → V/(A0+Kp) ⊕ V/(B0+Kp))`.
The required last rank is min(L,2q) because the first two dimensions are M−q. The diagonal map is the differential at p of the two projectivized coefficient vectors
`p ↦ ([a_i(p)]_i, [b_i(p)]_i)`,
up to harmless choice of nonzero denominator and coordinate charts. Precisely, the kernel of the derivative of each homogeneous coordinate vector modulo its value line is the preimage of A0+Kp or B0+Kp.

Now choose one actual u∈U, and a product chart with one fixed, nonzero coordinate in each factor at u. Let v be a variation vector in the L free coordinates, so the actual pure point path p(ε,v) is the product of the factor vectors of u with free coordinates replaced by their base value plus ε v. At u, all a_i vanish doubly and all b_i vanish at least simply. Write the genuine coefficient expansions
```
a_i(p(ε,v))=ε² Q_i(v)+ε³ C_i(v)+O(ε⁴),
b_i(p(ε,v))=ε L_i(v)+ε² H_i(v)+O(ε³).
```
The coefficients are explicit sums of original tensor derivatives in distinct factor directions; no arbitrary matrix entries are substituted for them. The two normalized projective coefficient vectors are regular at ε=0 whenever Q(v)≠0 and L(v)≠0.

Choose a projective direction chart v_k=1. The differential of the regular normalized pair at ε=0, as a map in ε and the remaining L−1 variation coordinates, has the following L columns modulo the separate value lines (Q,0),(0,L):
```
(∂_{v_j} Q, ∂_{v_j} L), j≠k;
(C,H).
```
The last column is the radial (ε) derivative. If the rank of this matrix at one actual direction is min(L,2q), then that rank also holds at an actual nearby nonzero ε: each rank minor is a regular rational function with nonzero value at ε=0, hence a nonzero rational function. The p(ε,v) chart at ε≠0 gives actual legitimate points of the Segre; the rank of its composed map is at least min(L,2q), and cannot exceed that target. The equality proves the odd critical rank.

When 2q<L, the direction-only derivative may already achieve 2q, and radial repair is unnecessary. When L≤2q, direction-only repair cannot reach L because the projectivized leading coefficient map is homogeneous and loses the radial direction. The displayed cubic/quadratic column is then essential for this method. There is no genericity assumption on the projected jet coefficient spaces; a rank claim must come from an actual common-site proof.

## 2. Exact characteristic-zero lifting of the modular certificates

Use integer original factor vectors at all selected U,V' marks, with nonzero factor vector entries. The base tangent generators and pure point vectors then have integer coordinates. In each row space A0 and B0, the nominal dimension tD is an a priori upper bound over Q; it follows from the t full tangents of dimension L+1 and t lines. The checker obtains rank tD exactly modulo 101, hence the same rank over Q. From the exact picked pivot columns of the row matrix mod 101, solve the rational row elimination with those same pivots. These pivots are invertible mod 101, and the rational relations have denominators prime to 101, so the pivot-normalized rational nullspace basis reduces to exactly the computed modular annihilator basis. This argument uses the nominal upper bound to exclude hidden additional rational rows and does not treat unrelated modular and rational nullspaces as the same.

The normalized leading coefficient and radial matrices use these annihilator rows and explicit integer Taylor direction sums. Every modular nonzero leading value and pivot denominator lifts. A mod-101 nonzero selected derivative minor thus proves the corresponding rational derivative minor is nonzero. The rank argument over Q in §1 yields an actual characteristic-zero parameter witness; it does not require guessing a small integer ε. Over C, existence of a rational-function nonzero minor in this chart proves generic rank as usual.

## 3. Three fully fixed finite examples

The companion AOP-AllFactors-OddJet-Certificates.py contains all original integer-factor entries and exact direction vectors; it performs no random search. It constructs A0 and B0 from the genuine mixed tangent and pure rows, checks their exact nominal dimensions modulo 101 with the characteristic-zero lift above, computes all Q,L,C,H coefficients, and verifies the actual projected derivative.

Actual Python execution exited 0:
- (2,2,2,2,3), s=7, base A0/B0 dimension21, direction rank4, full rank4, selected 4×4 determinant 100 mod 101. This is an independent Hessian-only repair of the previously proved filling case. Lower s=6 already proved.
- (2,2,2,2,2,2), s=9, base dimension28, direction rank4, with radial rank5, determinant81 mod 101. Here the room-one pure lower bound sD=63 of N=64 is attained. The one-dimensional remaining ambient quotient fills by adding a pure point not already in the span (pure cone spans all of V tensor C²). This gives all ranks; the shape is already known nondefective by CGG Theorem4.1, but the witness illustrates why the cubic/quadratic radial column repairs a specific failed same-sign split.
- **(2,2,3,5,5), s=23, base dimension143, direction rank10, with radial rank11, determinant14 mod 101.** N=300, D=13 so the room-one subabundant target is 299. This actual shared-site construction gives rank299. Adding a pure point outside the actual 299-dimensional linear span fills at 24. Therefore all ranks of this mixed shape are nondefective. Every axis has L_j=D−d_j≥d_j, and R=N−sD=1; the earlier arithmetic obstruction proves that not even a first eligible pure AOP split exists on any axis. A coordinate-ball packing cannot suffice either. Bibliographic novelty is not claimed, but no preexisting numerical rank alone is used.

This last example is a true nonbinary illustration of the unrestricted-repair problem. Its validity is local to the verified actual shape; it does not prove rank >16 for every k≥5, or cover arbitrary room-one formats.

## 4. Potential use

The general q>1 remaining obligation is to construct U,V', one true u and chart-direction v such that these Hessian/radial matrices meet the exact projected rank condition. A possible next step is to fix an explicit core in several factors and pair residual coordinate directions, sharing annihilator polynomials as in the existing near-unbalanced conormal proof. The q=1 theorem already proved a uniform sector by a different algebraic-dependence argument; it is not assumed here. None of these finite witnesses proves that the local condition is always attainable. Lean verification remains future work.
