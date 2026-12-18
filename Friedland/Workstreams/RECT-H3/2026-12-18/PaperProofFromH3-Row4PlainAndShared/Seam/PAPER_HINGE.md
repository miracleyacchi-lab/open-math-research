# Actual deficient-core hinge, row #4 (b≥600, lower unbounded seam)

Pinned sources: SIX_GATES §§3.1–3.3 at 770ee67351d44ac9d36489d8f7579c205863e9e1;
NINE_TWENTYFOUR §4 at 1660eff1a996e3ec08a68beabc19a621409667b0;
REPEATED_EIGENSLOT §§1,3,4 at 460ee1606f18e241b197b20950df43c90e6314b1;
SEAM_9_24 at 5c58829710602c07debca018ee104c7769434c83.
Scalar hypotheses come from the independently checked SmallWideUnboundedSeam148.
This note concerns only the lower seam.

## Exact one-receiver geometry

Fix the actual ambient middle space B, receiving projection P:B→V,
and physical primary owner U with P|U onto. Let C be the secondary
core label space, and E the actual k exceptional labels. Specify the
possibly deficient core map Yc:C→V. If dim V≤rank Yc+k, then there
is an onto map Y:C⊕E→V agreeing exactly with Yc on C: split V as
image Yc plus a complement and supply that complement from E only.
For the paper's mixed case, Yc kills D_*W' and its proposed rank is
min(K,p-d+r), with k=q+1. The numerical check K≤M-d+r is exactly the
whole-map capacity; no forced surjectivity on C is built into the lemma.

Now prescribe an injected full-target coefficient plane J:W→C and
its physical marking φ:W→U, with Pφ=Yc J and Yc J injective.
Assume the actual dimension match dim((C⊕E)/J W)=dim(B/U).
Define S=(P,U.mkQ):B→V⊕B/U. This is onto: lift the B/U coordinate,
then adjust the V coordinate using only U. Choose any linear
isomorphism from (C⊕E)/J W to B/U, and write Z for its quotient map.
A section of S lifts (Y,Z) to Ψ₀. The difference φ−Ψ₀J takes values
in ker S. Extend this difference from J W to all labels using
a left inverse to J, and add it to Ψ₀. Then
  PΨ=Y,  ΨJ=φ,  ker(U.mkQ Ψ)=J W.
If Ψx=0, then Zx=0 implies x∈J W, and Yc J injective forces x=0.
Thus U_j:=image Ψ is an actual physical secondary owner whose exact
full-target intersection with U is φ(W), whose projected marked maps
agree literally on the core, and whose whole quotient projection is
onto even when its core projection is deficient. When the physical
owner is already fixed, the separate intertwining-isomorphism theorem
lifts Y to its basis by splitting its kernel and correcting on W.

## Cauchy and thin-quotient endpoints

On each chosen disjoint pair, take W to use (1,1) and D_sW to use
((x-s)^(-1),(y-s)^(-1)). The two Cauchy ratios have nonzero determinant
when x≠y and the poles are distinct and avoided. This proves pairwise
directness of W,D_*W,D_0W at the literal specialization, while never
claiming directness of the triple sum. Spare coordinates are free.
This is the marked column calculation, not a rank of unmarked spaces.

Let B_core≤V be the exact span of the projected secondary core. The
kernel of the quotient map V⊗T→(V/B_core)⊗T is exactly B_core⊗T
(right exactness of tensor). The deficiency replacement therefore
only needs the primary rows to span in this thin actual quotient.
In the elementary linear-velocity case use v_l=s_l in the paper's
literal divided-difference formula at core label j. Each off-diagonal
difference quotient is 1, and the ordinary row supplies the omitted
diagonal term. Thus its marked row space contains Y(W)⊗z_j, for each
actual retained third mark z_j. If the image of that same W spans
V/B_core and the selected z_j form a basis, tensor exactness proves
H+(B_core⊗T)=V⊗T. Primary and secondary vectors are not chosen again
as independent hypothetical tensors.

## Status / remaining actual geometry

These lemmas formalize the physical one-receiver lift, exact prescribed
intersection, Cauchy specialization and quotient endpoint. They do NOT
prove that every set of marked foreground rows has its intended rank
in the original receiving space. Specifically, the p>ell_* projected
foreground still needs the actual external/no-repetition REP §1
rank minor (and the repeated NINE middle interval needs its own
correlated minor). The paper's generic local data must furthermore
be placed in one common polynomial/rational cyclic label family,
with a shared mark specialization and a return through the genuine
radial/partial/eta limits. None of these can be inferred from
whole-label onto, independent local placements, or the scalar capacities.
No common-chart rank or GridSpan theorem is claimed in this packet.
