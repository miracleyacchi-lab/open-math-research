# The all-even second-normal layer

This follows the graph model of the archived Dec 4 full-normal-sums theorem, but replaces the generic spectral and Hall arguments by explicit rank-one eigenbases and a four-group integer assignment. It does not supply the odd second-normal layer. The CauchyPlus.lean auxiliary module supplies the augmented rectangular interpolation argument.

Let E=L+2=a+b be even, m=E/2, a>=4, and m>=6. Then b>=m. The goal is a genuine simultaneous sum-independence witness at m ordered distinct labels. With such a witness, DirectPacking.span_of_direct applies: cE <= rL and E=2m imply c*m <= r*(m-1), i.e. c <= (r-c)(m-1). Every locally selected set of at most m labels follows by extension/relabeling from the one witness. All statements below are over C.

## 1. Pair types with simple explicit bases

Use first coordinate rows e_0,e_1,e_2,e_3 plus a-4 extras. Distinguish b pairs indexed by second-axis basis y_i. At label i take first vector
  x_i = w_i e_0 + v_i e_2 + e_3
with distinct nonzero v_i. Divide the second coordinates into four nonempty groups, with representatives. Let g be the representative of group 0, and h that of group 1, both selected among the m labels. They are coordinates, not vector sums.

The following extra radial products describe W, the radial annihilator. Write R=H(e_0,-), Q=H(e_2,-), and H_k=H(e_k,-).

* For each nonrepresentative j, use (e_0, y_j-y_rep(j)), so R_j=R_rep(j) and R is determined by four group values.
* For j ≠ g, use (e_1+θ_j e_0, y_j-y_g), so H_1,j-H_1,g=-θ_j(R_j-R_g). For the remaining equation use
  (e_0+e_1, y_g + (y_h-y_g)/(1-θ_h)).
  Its radial is H_1,g+R_h, so H_1,j=-R_h-θ_j(R_j-R_g). Fix θ_h=2 (and if needed θ_g=0). No general spectral criterion is involved.
* The b distinguished radial products force H_3,j=-w_j R_j-v_j Q_j.
* For each extra first row e_l, choose a selected support index p≠g and a vector ω_l in the hyperplane of zero coordinate sum with (ω_l)_p≠0. Use the b-2 pairs (e_l,y_j-y_g) for j≠g,p and the one pair (e_l+(ω_l)_p e_0,ω_l). Then H_l,j=C_l for all j≠p, and H_l,p=C_l-R(ω_l). This is the explicit eigenbasis of a rank-one graph map. An unused extra row can instead use all b-1 pairs (e_l,y_j-y_g) for j≠g and graph identically zero.

The total number of genuine pairs is b+(b-4)+b+(a-4)(b-1)=(a-1)(b-1)-1=ab-(a+b), exactly r at E=L+2.

For a selected distinguished mark i, contraction against y_i and x_i forces:
  R_i=0,  R_h-θ_i R_g=0,
  Q_i=0, Q_j=(w_j-w_i)/(v_i-v_j) R_j (j≠i).
  C_l=R(ω_l) if index i is that graph row's support, and zero otherwise.
The sign follows by substituting H_3 into w_iH_0+v_iH_2+H_3=0. The variables R and Q completely determine all first four rows.

For marks in groups 0 and 1, the admissible R is an arbitrary function on group coordinates 2,3, zero elsewhere. For mark in group2, choose θ_i=τ_i and use two basis vectors e_group3 and e_group0+τ_i e_group1. For mark in group3, choose θ_i=1/τ_i, and the two basis vectors e_group2 and e_group1+τ_i e_group0. Only group3 needs τ_i≠0, and if desired impose τ_i≠1 for both. At formal τ=0 this is a well-defined specialization of the expanded normal-sum matrix, even though the θ-coordinate chart is not defined for all group3 marks at that exact point. Rank conditions are imposed in the expanded matrix polynomial parameters before taking any reciprocals. The only mixed radial pair uses θ_h=2, independent of all τ.

## 2. Four-group test without a Hall theorem

Pick one selected mark in group0 (g), one in group1 (h), n₂=floor((m-2)/2) selected labels in group2 and n₃=ceil((m-2)/2) in group3. Start with group sizes (1,1,n₂,n₃), and distribute b-m unselected columns as described below. At τ=0 the two columns of each mark send to two separate target groups. Incoming counts are
  k=(n₂,n₃,n₃+2,n₂+2).
Initial target capacities (one R row plus one Q row per second-axis coordinate in that group) are
  c=(2,2,n₂+1,n₃+1),
componentwise <=k because m>=6 and n₃≤n₂+1. Add b-m columns one at a time to any unsaturated group until saturation at total 2m, and afterward put extras anywhere. Then the sum of min(actual capacity,k_i) is exactly min(2m,b+4). Choose that many independent source columns by selecting up to capacity in each target, including both columns of g (one in group2, one in group3); those targets each have positive capacity.

Take w_j constant w_group(j) within each group. For a fixed target, separately specialize w_target=1 and all other groups' w=0, while fixing v_j any pairwise distinct nonzero numbers. Each of the chosen columns on the target is the vector with constant coordinate 1 followed by the Cauchy entries 1/(v_source-v_target). CauchyPlus.cauchyPlus_kernel proves independence as the source count is <= target size+1. "Different target groups may use different w" is only the local witness; the common w comes from the finite intersection of the chosen column independence opens. The columns split by targets at τ=0. Hence there is a nonzero minor on the union at one common w and τ=0. That expanded minor is polynomial in (w,τ) (v fixed), so it is nonzero at some point with every required τ≠0,1. This establishes base-normal independence of the particular chosen coefficient columns, not independent sampling of actual normal two-planes.

## 3. Extra rows detect exactly the omitted coefficient slots

The number of omitted coefficient slots is 2m-min(2m,b+4)=a-4. Both slots of g were chosen, so every omitted one has support mark p≠g. Choose one extra graph row for that omitted coefficient. At p, the graph row can read either of its two coefficients: its basis planes in R have a free coordinate in the relevant target, possibly linked to one other coordinate, and the other basis vector in a distinct single target. Choose ω by taking the target representative vector with coefficient one and subtracting y_p to force zero sum. Its evaluation on R gives the desired coefficient since R_p=0. To ensure ω_p≠0, note the target is not in p's own group; the subtraction makes its coefficient at p equal to -1. No generic choice required. More explicitly the two free coordinates are:
* at g,h: group2 and group3;
* source2: group0 for the coupled basis plus group3;
* source3: group1 for the coupled basis plus group2.
This remains true after choosing nonzero τ. Thus each omitted coefficient is read in its own graph coordinate C_l, at its support mark only.

Now suppose forms at all m labels sum to zero. All summed extrapolated coordinates C_l equal zero, hence every omitted coefficient slot is zero. The chosen slots are independent by the base rank witness, so all other coefficients vanish. This is a genuine direct-sum witness for the whole forms, not just a quotient dimension bound.

Handling m<6 is finite (a+b≤10, b≤6 for a≥4), invoking the already verified small-width families; this is the only format certificate input. For m>=6 this route uses no finite parameter scan and no spectral black box.


## Module map

* `FourActual`: exact products for each of the five label types; radial and two-arm equations.
* `FourExtra`: literal row readout for each supported mark; zero criterion for normal forms.
* `FourCounts` and `FourRoute`: explicit integer distribution and an embedding of all chosen slots including the two anchor slots.
* `FourCauchy`: square color blocks witnessed separately and made simultaneous in one set of weights.
* `FourChosen`: the common nonsingular chart for the entire chosen block, after moving away from the zero-coupling specialization.
* `FourBuild`: the radial configuration for the chosen chart; readouts for the omitted-slot complement.
* `FourDirect`: actual full normal sum independence and disjoint-slot component tests.
* `FourEven`: the critical-rank count, common tangent construction, exact bounded integer grid, and the finite small-width fallback.

Do not infer the odd layer or the unrestricted H3 theorem from this range.
