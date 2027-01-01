# Delete-promote physical visibility lower bound and sparse actual cubic tests

PAPER supplement to MarkedWidthOne-BilateralVisibility and the fixed-format small-loss dispatcher. Supplies exact checkable inequalities using TRUE marked child/delete/promote ranks, plus finite polynomial tests of the physical bilateral cubic coefficient at a fixed actual tuple. No arbitrary matrix genericity or universal visibility assertion. No Lean/H3 change.

## 1. Actual delete/promote rank criterion

Keep the exact CP0806 quotient notation: common true core labels, S dimension r, reduced actual U_l dim G, true donor J_D onto and receiver J_R injective, K=ker J_D, Q=coker J_R. For a particular donor owner l let J_D^- be its actual donor map with that ONE ordinary owner removed from the quotient tangent domain, retaining all r core pure-radial labels (l's radial label remains external). Let Δ_l be the exact lost donor rank
    Δ_l=rank J_D−rank J_D^-.
Then for the actual component projection P_l:K→U_l,
    dim P_l K = dim K−dim ker J_D^- = G−Δ_l.
Indeed zero l-component is precisely ker of the shortened true domain map. This is an exact actual dimension, not an arithmetic room estimate.

Fix a genuine nonzero receiver split-factor vector w and promote that same external core label l into the receiver quotient domain by adding its actual subspace w⊗U_l. Let J_R^+(l,w)=[J_R, w⊗U_l]. Its physical rank gain
    a_l(w)=rank J_R^+(l,w)−rank J_R = rank(π_Q(w⊗−):U_l→Q)
is the exact rank of that projection. This is precisely the local marked receiver promotion rank at actual common labels (all core radials unchanged), not a generic duplicated-label matrix. If one has actual generic rank theorems for both marked child profiles (original and delete/promote) in the same unrestricted physical label space, their nonempty generic rank opens intersect; receiver promotion adds an independently variable actual w and can be proved generically, then simultaneously chosen with remaining true ranks. Do not infer a_l or Δ_l from raw parameter room if the child may be defective.

For the genuine single-owner tilt transfer Φ_{l,w}=π_Q(w⊗P_l) restricted to K, elementary subspace dimension gives
    rank Φ_{l,w} ≥ max(0,dim P_l K + a_l(w)−G)
                  = max(0,a_l(w)−Δ_l).
Reason: kernel of projection U_l→Q has dimension G−a_l, intersecting P_l K can remove at most that many dimensions. Thus if a_l(w)−Δ_l≥j, that ONE actual owner displacement repairs j needed dimensions. In particular j=1 if a_l>Δ_l; j=2 if a_l≥Δ_l+2. This is a rigorous rank test based on actual marked delete/promote evaluators (including systematic binary exact evaluator when its true scope applies), without generic transverse assumption between P_l K and projection kernel. It generally does NOT succeed in the small-small-room hardest case; the inequality is only a lower bound.

One can likewise collect physical receiver vectors simultaneously in the map
    T_l:U_l→Hom(C_R,Q), z↦[w↦π_Q(w⊗z)].
Its rank β_l=G−dim(U_l∩Z_R), with actual Z_R defined in fixed-format dispatcher. Restricting to P_l K has rank at least β_l−Δ_l (or zero). This directly lower-bounds the summed physical input covector span contributed by all directions of that owner: choosing a basis of C_R and Q identifies row span with dual of the combined map K→⊕_w Q. β_l may be certified by actual evaluations of this family, not by assuming independent rows; single promotion a_l(w)≤β_l gives a lower bound. Output span ≥ rank Φ_{l,w}. Thus these estimates can certify the smaller exact rank-one/rank-two criteria when strong enough, but they do not guarantee them for every partition.

## 2. Exact finite cubic test at a fixed actual tuple

Use the proven bilateral Schur notation (MarkedWidthOne-BilateralVisibility), assuming all physical primary one-way maps D_B=0. The true cubic coefficient of Schur is
    V(B,C)=F_B C Y_B,
where F_B and Y_B depend linearly on the physical donor displacement B, and C is the physical receiver displacement. Thus V as a matrix is homogeneous degree TWO in the actual B-vector parameters, degree ONE in the actual C-vector parameters. It is the leading candidate at t²s in the genuine block deformation, not an independently chosen matrix.

Choose the literal physical generator bases B_α (one donor owner moved by one actual receiver-factor basis vector) and C_β (one receiver owner moved by one actual donor-factor basis vector). All these are allowed; their sums are the corresponding simultaneous real owner displacements. The cubic coefficient is identically zero on the actual physical parameter product iff for every β one has
    V(B_α,C_β)=0  for all α,
    V(B_α+B_γ,C_β)=0  for all distinct α,γ.
Proof: expansion in independent B coordinates has only squares and pair products. The first evaluations give all square coefficients; subtract two square values from the pair value gives the mixed coefficient F_(B_α) C_β Y_(B_γ)+F_(B_γ) C_β Y_(B_α). Vanishing at every C basis then means every linear C coefficient vanishes. Conversely obvious. In particular whenever the cubic coefficient is nonzero (at required j=1), there is an actual witness using AT MOST TWO donor owner/basis displacement directions and ONE receiver owner/basis direction, possibly two directions of the same donor owner. These are literal genuine label motions, not sparse arbitrary matrix entry assignments. Their nonzero evaluated cubic term gives a real rank-one Schur recovery (choose small nonzero t,s). This can dramatically reduce computation to check the first possible bilateral repair in a small-loss exact tuple.

For j≥2 seeking rank≥j already in the cubic coefficient, every j×j minor of V is a polynomial of degree≤2j in B and ≤j in C. If one such minor is nonzero, some monomial involves at most2j B generator coordinates and j C coordinates. Set all other coordinates zero to keep that monomial; the restricted polynomial is still nonzero. Since the individual coordinate degrees are at most the respective bounds, a product grid of 2j+1 distinct scalars for each retained B coordinate and j+1 for each retained C coordinate contains a nonzero evaluation (elementary univariate polynomial-zero induction). Thus if cubic rank≥j attainable, an actual witness exists involving at most2j donor directions and j receiver directions. This is an exact sparse test bound, not a claim all cubic maps linear or output/row spans sufficient. A nonzero minor of order j on V supplies rank≥j of the true Schur family via its leading (t²s)^j coefficient, since primary zero. If cubic coefficient identically zero or cubic rank insufficient, higher Taylor terms of the exact bilateral Schur may still recover; no defect conclusion.

The generator tests above are exact closed-form polynomial arguments for actual owner-displacement parameters. No arbitrary independent matrix entries, finite tensor-rank scan or claimed actual format witness is introduced here.
