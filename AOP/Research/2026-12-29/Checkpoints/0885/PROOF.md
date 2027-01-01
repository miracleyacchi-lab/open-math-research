# Explicit spare-channel / redundant-owner physical transfer gates

PAPER addendum to MarkedWidthOne-BilateralVisibility and the fixed-format small-loss dispatcher. Gives actual first-order visibility and full repair under concrete coordinate receiver/owner-deletion conditions, with ordinary core rank inputs rather than assumed arbitrary matrix entries. Works for any repair rank within the stated capacities, including j=1,2. Does not solve the small-small-room case generally and is not unrestricted AOP/Lean closure.

## 1. True marked receiver coordinate channels

Use the actual CP0806 common-core quotient: r labeled true pure core marks in ambient W dimension P, S=span dimension r, Wbar=W/S dim H=P−r, each reduced U_l=(T_aff,p_l+S)/S dim G. The genuine common generic-core rank hypotheses and width1 radial-addition results are as in MarkedWidthOne-BilateralVisibility (for example H≥G suffices for all U_l dimG on a common actual open). The physical split C_d=C_R⊕C_D has true receiver injection J_R and donor onto J_D, with Q=coker J_R and K=ker J_D. Donor moves w_l∈C_R yield the exact physical one-way Schur map
    Φ((z_l)_l)=π_Q Σ_l w_l⊗z_l.

Suppose the receiver's original actual marks are placed on coordinate labels e_j of its actual width u, with distinct owner groups I_j of size k_j. For each group, assume the exact underfull width-one rank
    dim Z_j = k_j G ≤ H,  Z_j=Σ_(i∈I_j)U_i.
Then J_R is actual injective (each coordinate group independent) and coker splits into independent physical channels
    Q=⊕_j e_j⊗(Wbar/Z_j).
These width-one underfull inputs are genuine from any ordinary core lower theorem at floor(P/(G+1)), because own count k_j obeys k_j(G+1)≤H+k_j≤P and adding the other pure radial labels gives exact rank as previously proved. Distinct fixed receiver coordinate labels do not constrain the core variables (all relevant rank-open proofs can use the same core). The donor local rank conditions below likewise must be genuine, not merely rooms.

## 2. Lower correction via a complete spare channel

Call receiver channel j a COMPLETE SPARE if
    (k_j+1)G≤H.
For every ACTUAL donor owner l, the width-one underfull theorem applies to group I_j enlarged by l: k_j+1≤r since owner sets disjoint and selected l exists; (k_j+1)(G+1)≤H+k_j+1≤P. Therefore under the same accepted core lower input, on a common nonempty core rank-open,
    dim(Z_j+U_l)=(k_j+1)G, Z_j∩U_l=0.
This holds simultaneously for all finitely many relevant spare channels and donor l by true generic-core rank opens (actual labeled subsets). Thus projection π_j:U_l→Wbar/Z_j is injective for every donor l on this SAME common core set. This is the exact geometric gain from a spare channel: not just residual dimension G but actual no-overlap with donor tangent directions.

Let κ=dim K actual donor relation dimension. If some donor owner l has its deletion map J_D^- injective, then P_l:K→U_l (owner component) is injective, since a relation with zero l component is exactly a relation in J_D^-. This deletion rank is a true marked child property, must be proved (e.g. may follow from its own coordinate rank witness). Moving that single owner with w_l=e_j in ANY complete spare channel (all others unmoved) gives exact physical map K→Q containing component π_j P_l, injective. Thus ALL κ relation directions repaired, for lower where κ is the needed repair. This also works for j=κ=1,2 etc without any general rank-space assumption. If κ=1 no donor deletion proof is needed: there exists owner with nonzero projection because K⊂⊕U_l, and its projection becomes injective.

More generally if the receiver has at least κ COMPLETE SPARE channels, no individual deletion condition is needed. Pick distinct donor owners l_1,...,l_m with m≤κ such that the joint projection K→⊕_(a=1)^m U_(l_a) is injective. Existence: intersection of kernels of all projections P_l is zero, so greedily add an owner reducing remaining kernel dimension by at least1 until zero; at most κ additions. Assign each selected owner its OWN different spare receiver coordinate e_(j_a) and physically move only it there with w_(l_a)=e_(j_a). The resulting true Φ into the independent receiver channel quotients contains the map z↦(π_(j_a) P_(l_a)z)_a. Every component projection π injective on its respective U_l; joint projection is injective. Thus rank Φ=κ, closing all donor relations. This is a concrete actual geometry repair, not a condition on arbitrary row/output spans. In particular two complete spare channels always suffice for actual j=κ=2, or one if one owner deletion makes donor independent.

This gate requires true Q of sufficient dimension automatically (each complete spare channel ≥G). It is more appropriate when the required side is lower and the other side has large spare room. It does not assert such a channel in a small-small-room split where total receiver coker dim<G.

## 3. Upper correction via redundant donor owners and receiver scalar probes

For upper goal fill actual Q (dimension γ), retain the coordinate receiver with underfull group Z_j. Let Q_j=H−k_j G its scalar channel coker dimension, and choose one distinct actual donor owner l_j for every nonzero Q_j. Require Q_j≤G. Assume that the enlarged WIDTH-ONE marked group I_j plus that donor owner l_j spans Wbar, i.e.
    Z_j+U_(l_j)=Wbar.
This is true on a common generic labeled open if ordinary core tangent rank at k_j+1 own marks is maximal and the other r−k_j−1 pure radial additions supply the corresponding overfull width-one span, as proved in MarkedWidthOne-BilateralVisibility, since (k_j+1)G≥H. It also can use that note's lower-only overfull criterion when applicable. Hence the actual projection π_j:U_(l_j)→Wbar/Z_j is surjective. No assumption that actual projections of arbitrary tangent planes are freely chosen.

Require that deleting ALL selected donor owners from its ACTUAL J_D still leaves onto T_D. This is actual simultaneous redundancy, not merely deleting each individually. One elementary sufficient proof is when donor marks are also placed in coordinate bundles, each actual overfull width-one rank persists after all its selected owners removed; apply the same real width-one theorem to those remaining owner groups and all shared radial labels S. In particular for donor coordinate width v one can place enough ordinary owners per channel ≥ceil(H/G)+#selected removals at that channel (with true overfull rank gates verified).

Then true K→⊕_j U_(l_j) is onto: any tuple of desired components at the selected owners induces a vector in T_D via their original donor labels, and by onto remaining donor map can cancel it in actual relation. Thus choose physical donor motion for each selected l_j only into its intended receiver coordinate e_j. The induced Φ is onto all Q_j independently since all selected components are independently specifiable in the true relation kernel and each actual target quotient projection is onto. Every receiver conormal filled, rank Φ=γ. This works for j=γ=1 (one redundant actual owner), j=2 (one if only a dimension2 coker channel, two if two channels), and arbitrary γ within the stated number/capacity of genuinely redundant owners. No arbitrary independent scalar matrix controls are presumed.

## 4. Scope

These proofs offer explicit actual marked-child/physical visibility gates that use only accepted core ordinary ranks plus coordinate-bundle and donor-delete rank facts. They do NOT require a previously unproved general transverse arrangement of U_l. But simultaneous true donor deletion ranks are essential: mere redundant arithmetic count or each deletion separately onto is insufficient for the global surjective component map. Lower complete spare channels require enough receiver gap, upper deletion redundancy enough donor kernel dimension (each fully redundant deleted owner consumes G dimensions). In the hard small-loss split with BOTH actual K and Q smaller than G, these strong sufficient gates may not apply; the actual small-rank visibility or bilateral higher-order map remains to be proved. The result gives honest coverage of broad mixed configurations with slack on one side, not universal fixed-format AOP, not a proof critical small-small-room cases all pass.

No tensor computation or finite numerical rank inference is used for these exact actual map proofs.
