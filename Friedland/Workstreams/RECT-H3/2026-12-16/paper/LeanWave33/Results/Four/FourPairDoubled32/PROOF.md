# Splitting the doubled jet into opposite systems

Let J be the regular labels, S the partner labels, τ:S→J injective,
I=J⊕S, and K the opposite labels. Write σ=[id,τ]. Fix injective slopes
t:J→ℂ and T:K→ℂ. Put m=|I| and assume |K|=m+1. Write Y,Z for the
middle and third vectors on I; W,R for those on K. Every regular
middle vector must lie in the span of the other regular middle
vectors. No span by the complete set of vectors is implicitly assumed.

Take planes G=⟨e₀,e₁⟩ and H=⟨e₂,e₃⟩. The actual first factors and
first jets are

    x_i=e₀+t_{σ(i)} e₁,   q_i=t_{σ(i)}^p e₂+t_{σ(i)}^r e₃,    i∈I,
    x_j=e₂+T_j e₃,        q_j=T_j^w e₁,                       j∈K.

A second velocity d is e₃ at the partners and zero elsewhere.
All exponents are arbitrary naturals. A pair of sheets U,V means
two bilinear forms on the original middle and third spaces.

## Exact erasure and defect

For two labels of one plane whose slopes differ, subtract the B-arm
of one from the C-arm of the other to obtain vanishing of both plane
entries at the crossed middle/third vectors. The same vanishing on
the diagonal is an A-arm. On the G plane, at a partner's third vector,
the only potentially absent regular middle factor is its twin. It too
vanishes by the regular erasure hypothesis. At a regular third vector
the only potentially absent partner is its own, say s. The B-arm
then leaves only

    (U,V)(Y_partner(s),Z_regular(τ(s))) = λ_s (−t_{τ(s)},1).

Thus the possible defect is at most one scalar per twin and no scalar
elsewhere on these label pairs. No independence of the λ_s is used.

## Directional tests

In both directions a normal row is U(y_i,z)+s_i V(y_i,z)=0 for all z,
and a hit is U(y_i,z_i)=V(y_i,z_i)=0. Write [x,y]_p for the divided
difference of T^p with its polynomial extension to the diagonal.
For a source list i, comparison subset ι(j), and slopes s, the test
called Missing requires some linear forms L_i on the middle space
satisfying

    [s_{ι(j)},s_i]_p U(y_{ι(j)},z_i)
      + [s_{ι(j)},s_i]_r V(y_{ι(j)},z_i) = L_i(y_{ι(j)})

only when the slopes differ or ι(j)=i. In particular no missing
off-diagonal comparison is postulated. The checked first-jet identity
supplies precisely L_i from the second basis vector of the source
plane evaluated in the auxiliary trilinear form at z_i.

* DetectH: require that H normals, I hits, all crossed K evaluations
  zero, V zero on both crossed regular-partner evaluations, and
  Missing on I with ι=regular inclusion and powers (p,r) force U=V=0.
* DetectG: require that G normals, K hits, the exact defect conditions
  above, and Missing on K with ι=id on the pair (V,0) and powers
  (w,0) force U=V=0.

These are conditions on the same underlying arrays. At this stage
they are not independently specialized. For a solution of the doubled
jet system, both crossed regular-partner evaluations in H follow from
the two orientations of d and equality of x,q there. All remaining rows
follow from the ordinary arms, exact erasure and the first-jet identity.
DetectH and DetectG kill all four sheets. Basis expansion gives F=0;
the previously proved two-parameter pencil and grid bridge then give
GridSpan 4 b c (2m+1). This is a conditional theorem matching the
actual number of labels, not the existence of these simultaneous data.
