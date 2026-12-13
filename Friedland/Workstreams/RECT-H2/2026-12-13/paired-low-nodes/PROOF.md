# A three-pole rank bound with shared low nodes

Use the existing floor-zero chart with b=3a+g, c=3u+d and r=5a+2g=4u+d. Choose x,k≥0 with a+x≤g, 2x≤a, 2k≤u and u+k≤d. We obtain the lower bound

\[
\operatorname{rank} R \ge au+2xk.
\]

Consequently if a>0 and ad≤au+2xk+r then the actual tangent map admits a bounded grid witness at r. The shared-parameter lemma applies because three poles require 2a≤2g. In this argument only r equal to the requested ceiling is used in the final reduction.

## The right chart

Take distinct nonzero poles λ₀, λ₁, λ₂ and distinct nonzero low nodes z avoiding all three poles. A separate monic quartic for each right group b has prescribed values f_b(λᵢ)=λᵢ/S_bi with S_bi nonzero. The existing disjoint_quartics lemma arranges simple, disjoint roots avoiding zero and all low nodes. Put β_bl=M_bl(z_l−λ₀)/f_b(z_l). The actual Cauchy row at pole i is

\[
N_i(l,b)=S_{bi} M_{bl} (z_l-λ_0)/(z_l-λ_i).
\]

ScaleActual proves this formula simultaneously, using the same actual polynomial parameters at every pole.

Reserve a private node c(b) for every group and an extra node t(j) for each of k disjoint pairs f(j), h(j). Set M to 1 on a group's private and assigned extra nodes and 0 elsewhere. Set S_b0=1. For each pair j apply the functional
\[
D_j(V)=V_{t(j)}-V_{c(f(j))}-V_{c(h(j))}.
\]
It annihilates the zeroth pole in every group. The difference of the ratios at the extra and private node is nonzero at each of the other two poles. This follows by cross multiplication, giving the product of the node difference and the pole difference. Choose S_b1 and S_b2 by division by the corresponding differences. The two values of D_j are then (1,1) for f(j) and (1,2) for h(j). Groups outside that pair have both values zero.

## Left selectors and independence

Use the first a rows of the left map at pole zero as the identity. The next x rows use different inputs i and i+x at poles one and two. This is possible since 2x≤a. Restrict the resulting matrix to all au primary rows and the 2xk paired rows. A dependence, evaluated with D_j at the two inputs, gives coefficients v+w=0 and v+2w=0. Both vanish. The private coordinates now eliminate all primary coefficients. This is TwinLinear.independence and Twin.rank_bound.

The previous projected_dimension, nullity and nodes identities turn the rank inequality into the required kernel dimension. JointWitness.of_slot_data, full_owner_witness and bounded_of_complex complete the passage to a single tuple fixed before the arbitrary target tensor. This proves (43,63), (52,76), (53,76) and (53,78) in particular.

The band 16b≤9r, 11c≤9r, 4r≤5c gives x=⌊a/2⌋, k=d−u. At most d−u≤r units are lost to rounding. At (b,c)=(99t,144t), t≥1, the ceiling is 176t. The same construction gives the entire family. The full rectangular H2 still requires the complementary arithmetic cases in TwinWidth.Remaining.
