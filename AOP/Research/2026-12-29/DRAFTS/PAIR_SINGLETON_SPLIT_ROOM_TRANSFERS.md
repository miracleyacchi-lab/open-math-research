# Larger-axis exact pair/singleton terminal reduction and small-room transfers

Status: proposed arithmetic/geometric corollary of the mixed binary-axis theorem; secondary audit pending for that theorem. This note distinguishes available same-sign reductions from unrestricted AOP coverage.

Let X=P^{c−1}×Y, with c≥2, other-space parameters L=Σ(d_i−1), M=∏d_i, h=max(d_i−1). Put D_c=L+c. Assume c≤L, h≤L/4, M≥(L+2)^4. Consider a pure critical rank s (floor or ceil of cM/D_c). Write s=ct+j, 0≤j<c; put q=M−tD_c−j and R=cM−sD_c=cq−jL. Partition the chosen axis into binary and singleton blocks, each block of size d=1 or 2; assign s_i=dt+ℓ_i full marks to it, with Σℓ_i=j. Each block receives exactly γ_i=s−s_i common directional pure fibers from the full marks in the other blocks, by the actual direct-sum specialization of AOP. Its nominal room is
R_i = dM−s_i(L+d)−dγ_i = dM−s_i L−ds = d q−ℓ_i L.
These rooms sum to R. Singleton block states are proved by independent generic Y tangents and simple lines (see bounds below), and binary states by the mixed common-direction theorem. Shared actual point choices are simultaneous nonempty opens on the common tuple parameters, just as in the exact AOP split proof.

Put p=floor(c/2), ε=c−2p. Among partitions into d=1,2, the largest number of pairs gives the greatest total subabundant integer capacity and the smallest total superabundant requirement, by floor(2x)≥2floor(x) and ceil(2x)≤2ceil(x). Therefore the exact same-sign existence tests for these size-1/2 partitions at the pure critical s are:

- If R≥0: j≤p floor(2q/L)+ε floor(q/L).
- If R≤0: j≥p ceil(2q/L)+ε ceil(q/L).

For subabundance q≥0 (from R≥0,j≥0). Choose nonnegative integer extras ℓ_i up to the indicated floors to sum to j whenever the capacity test holds. Conversely even allowing negative ℓ_i cannot exceed total capacity. For superabundance q≤jL/c<L, so if q≤0 choose arbitrary nonnegative extras, and if 0<q<L use the nonnegative ceilings as minimum extras and distribute any remaining extras up to d per block (possible because j≤c). Thus these inequalities really are exact for the class of such partitions, with s_i≥0. In this critical range t is enormous and every chosen s_i≥1. Because c≤L one has s≤M/2+1, giving γ_i≤M/2; the mixed binary theorem applies. For singleton subabundant case q<2L: the critical rank implies |R|<D_c≤2L and q=(R+jL)/c< L+2L/c ≤2L, so the singleton extra cap≤1. Superabundant singleton also has ℓ_i≤1 as above. Hence singleton states use at most t+1 tangents, independent by original Y stationarity because t≤M/(L+2)+1 (including the wrap to the next multiple of c) and M≥(L+2)^4; the stationary independence bound still has slack greater than (L+2)^2−1. Their generic independent simple-line contribution extends until saturation, so these are genuine expected states.

In simpler ranges:

- Below critical: grouped j=0 always works, q≥L works (any extras), and L/2≤q<L works exactly when j≤floor(c/2).
- Above critical: q≤0 always works, and 0<q≤L/2 works exactly when j≥ceil(c/2). For L/2<q<L the test would require at least c extras and cannot work since j<c.

If the lower expected rank has j_lower not wrapping upon adding one, then upper j is j_lower+1 and upper q is q_lower−1. Both pair criteria hold in particular when L/2≤q_lower≤L/2+1 and ceil(c/2)−1≤j_lower≤floor(c/2). If the rank is perfect, the same-sign equality is especially useful when all pairs receive one extra (c even, j=c/2,q=L/2), or when j=0. Other perfect or near-perfect residues may fail these limited split tests. This failure is not evidence of defectivity.

Small-room transfers can enlarge coverage without another split search:

1. If the upper expected rank fills with integer overshoot at most 2, the lower expected rank is independent by the triangular loss argument. The stationary growth lemma on the original irreducible tensor representation gives strictly increasing positive tangent-increment losses before filling. A defect at the lower rank would incur loss ≥1 there and ≥2 at the next rank, total≥3, contradiction.
2. If the lower expected rank is independent and its positive ambient room R is at most 3, the next rank fills. Here is an elementary geometric proof. Let W be the quotient by the actual lower-rank tangent span, of dimension R. The irreducible closure of projectivized nonzero images of the pure Segre under this quotient spans P(W), because pure tensors span the ambient. If this image is a curve, a factor-coordinate line on the Segre has a nonconstant restriction somewhere: otherwise on a general pair of pure tensors one could vary each factor in succession along such lines, keeping the same projection all the time, forcing the rational map constant. On the chosen varying factor-line its nonconstant linear quotient has image a full projective line. The irreducible image curve would therefore equal that line, contradicting its nondegeneracy in dimension≥2. Thus if R≤3 the image is the entire P(W) (for R=1 a point, R=2 a nonconstant curve, R=3 a surface). Over C its generic differential has rank R−1; the corresponding pure line plus derivative has full R-dimensional image in W. Adding that actual tangent fills. This uses the exact quotient of the actual lower-rank witness, not a generic substitute for its kernel.

These transfers are sufficient tests only. No first pure same-sign split is guaranteed in all residues, and a proof of arbitrary larger-axis states still needs genuinely shared marks.
