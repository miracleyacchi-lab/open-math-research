# Square joint singleton anchors: nine symbolic witnesses and all prefixes

## Scope and status

This is a simplification of the actual square overmark ingredient in SQUARE-H2, not a proof of all H2 and not a Lean kernel receipt. It uses the already derived explicit singleton-anchor jet compatibility and ordinary cross proofs. The full literal joint-sector regression was executed locally in F_1009 for all nine profiles (h,j,e) in {3,4,5} x {0,1,2} x {0}, with all 55 nonempty evaluation prefixes passing. There is no large numerical witness required for these nine profiles in the mathematical proof. Old sources and other workstreams are preserved.

Pinned source 17a6717349d7966407dccf38c45b332a06a19d6b; previous jet proof bc05a897c7b98dc989f7f9ef56a6ada138bc4d1d; ordinary cross proof 91b7671f633a9a9be1284eda37166fa5523f3ced. Original retained uniform-satellite-overmark/PROOF.md and certify.py (blob 2da4a9dbb647daa587ffff2d8624bb25261f9e9e); actual square-only layout SatelliteSquareLayout.lean (blob ef505adb842f3227c9953eb6f88ba5e6123daf77), budget plan (blob 64b3c26769cfd879898a274d19c71337d0ce62fd), and raw integration (blob 3be2dc0aa181aaaab30a022888bf33ac50eadaa3).

## 1. Correct dependency scope

The original rectangular overmark library has 22 ordinary cross + 36 joint + 4 jet cross templates = 62. In the square layout no residual unmarked columns occur: e=0. Thus only 12 joint and 4 jet cross profiles are needed, together with the 7 ordinary cross profiles indexed 0..6 (all other ordinary cross profiles have unmarked columns). The earlier 22 ordinary symbolic witnesses cover those seven; the earlier three singleton-anchor jet-cross witnesses cover three of four jet-cross profiles. Hence before this turn the square-specific mathematical obligations were 13 (12 joint + one general-anchor cross), not 37. The other 24 remaining joint profiles belong to the more general rectangular overmark library. This is a dependency simplification opportunity, not a claim that existing Lean import lists have already been pruned.

## 2. Joint-sector coordinates and legitimate jet gain

Let h=3,4,5; j=0,1,2 residual satellites. The h anchor marks are (x_t,e_t,e_t), t=1,...,h, x_t=(t^2,t,1). All triples of distinct x_t are independent by Vandermonde. Each satellite has two private long coordinates w_s,u_s, and three marks with first factors e_i (i=0,1,2), both private long factors w_s+i*u_s.

Use the literal joint sector (anchor-anchor and both ordered anchor-satellite regions). Separate satellite-satellite regions have their own nonzero polynomial rank conditions. In the anchor-anchor part every diagonal is zero and every offdiagonal cell F_{ab}=A_{ab} L_{ab}, L_{ab}=x_a cross x_b. This gives h(h-1) independent scalar unknowns; for a!=b each annihilator intersection is exactly one-dimensional.

As proved in satellite-jet-cross-unification, the ordered anchor/satellite sectors consist of independent P_{s,t},Q_{s,t}. Evaluating a private vector v at the other long coordinate reads P or Q multiplied by L_t(v), where
c(t)=(1/t^2,-2/t,1),
ell_i(v)=v_1-i*v_0 (private coordinates (v_0,v_1)),
L_t(v)_i=c_i(t)*ell_i(v).
In particular L_t(u_s)=c(t); L_t(w_s),L_t(u_s) are independent and span x_t^perp. Any three distinct c(t) are independent. Moreover x_a dot c(b)=(a/b-1)^2 is nonzero for distinct positive a,b. All these are exact rational identities.

For each satellite choose a complementary set R_s of h-3 anchor labels, and put T_s={1,...,h}\R_s. Move only point i=2 of satellite s in its first long factor by epsilon*sum_{t in T_s}e_t. The earlier actual first-order dependence proof yields exactly Q_{s,t}=0 on T_s. Each satellite's diagonal relation calculation uses actual private tangent rows and their derivatives, not arbitrary new directions. Thus the joint deficit is D=h(h-1)+j(2h-3). Take one external pair (u_s,sum_{t in T_s}e_t) per satellite: this kills exactly the three P_{s,t} for t in T_s, by invertibility of the three c(t) columns. No anchor-anchor contribution occurs in these probes. Remaining cross scalars are P,Q at R_s only.

## 3. Three-edge probes for the anchor-anchor cells

For any ordered triple (a,b,c) of distinct anchors, the probe (e_a+e_b,e_b+e_c) reads exactly the three cells (a,b),(a,c),(b,c), since (b,b) is zero. Their covectors x_a cross x_b, x_a cross x_c, x_b cross x_c are independent, because x_a,x_b,x_c form a basis. This kills exactly those three scalar unknowns. The following disjoint directed-edge lists give all the indicated cells:

h=3: (1,2,3),(3,2,1). Covers all six ordered cells.
h=4: (1,2,3),(2,1,4),(3,4,1),(4,3,2). Covers all twelve.
h=5: (1,2,3),(1,4,5),(2,4,1),(3,2,5),(5,3,1),(5,4,2). Covers eighteen of twenty, leaving exactly (3,4),(4,3).

For h=5,j=0 use only the first five triples. The five remaining cells are (5,4),(5,2),(4,2),(3,4),(4,3). The probe (e_5+e_3,e_4+e_2) reads (5,4),(5,2),(3,4) (the other cell (3,2) was already killed). Their lines are independent: L_54,L_34 span x_4^perp, and L_52 is outside it by independence of x_4,x_5,x_2. A final probe (e_4,e_2+e_3) reads the two remaining independent lines L_42,L_43, and kills both. The prefix gains are 3 six times and 2 once. This avoids the pitfall of leaving the two reverse arcs on a single annihilator line until the last probe.

## 4. Finish all nine profiles

Use the j pure-satellite probes of Section 2 first, then the anchor probes. All preceding groups gain precisely three until the final step.

h=3, j=0,1,2: R_s empty. There are j+2 probes and nothing left.

h=4: choose R_1={1}, R_2={2} when those satellites exist. Four anchor probes kill the core. For j=0 done. For j=1 take (e_1+w_1,e_1+u_1). The diagonal anchor cell is zero and private-private contributions do not belong to the joint sector, so the two remaining variables are read on independent L_1(w_1),L_1(u_1). For j=2 take (e_1+e_2+w_1+w_2,e_1+e_2+u_1+u_2). The anchor core is already zero; the four active columns span A^*, since they consist of bases of the distinct planes x_1^perp and x_2^perp. Thus the probe gains three and leaves a one-dimensional kernel. A nonzero conormal is detected by some coordinate pair (take the long coordinates of a nonzero tensor entry), so one final probe kills that last dimension. Counts are 4,6,8; last gain 3,2,1 respectively.

h=5, j>=1: choose R_1={3,4} and R_2={1,2} if present. Use all six anchor triple probes, leaving A_34,A_43 and both P,Q at R_s. Take (e_3+u_1,e_4+u_1) and its transpose. In the first, the three unknowns A_34,P_{1,4},Q_{1,3} occur on L_34,c(4),c(3). The last two lie in x_4^perp,x_3^perp respectively, but are not in the common line. Pairing with x_3 and x_4 kills the last two coefficients, then the first. The transpose kills A_43,P_{1,3},Q_{1,4} similarly. For j=1 done with nine probes. For j=2 four remaining variables are P,Q for satellite 2 on labels 1,2; probe (e_1+e_2+w_2,e_1+e_2+u_2) reads two bases of distinct planes and gains three. One coordinate probe finishes the one-dimensional kernel. Total twelve probes. For j=0 Section 3 already gives seven probes with the required gains.

In every profile E=ceil(D/3) and every prefix of length l has gain min(3l,D). For the nonsaturated last step the explicit lower rank gain above is important; full saturation alone would not imply all earlier prefix ranks when D is not divisible by 3.

The local choices may have degenerate satellite-satellite crosses elsewhere. This is harmless because they are genuine witnesses of the *literal restricted joint-sector* rank condition on the same support-restricted polynomial parameter space. For the actual global construction, the independently witnessed ordinary cross and other sector minors, the true divided-dependence pivots and the joint-sector minors have a nonzero product on that space. Use the existing common-specialization and triangular assembly. Do not assert global rank of a tuple having repeated private bases.

## 5. Consequences and remaining work

The nine joint profiles now have symbolic proofs. With the seven relevant ordinary cross and three earlier singleton-anchor cross profiles, the square library has 19 of 23 templates replaced mathematically; only the three h=6,e=0 joint profiles and h=6 jet-cross profile remain in the general square overmark theorem. A tighter head-count bound may eliminate the h=6 boundary from the actual H2 proof, but the archived schedule dispatch and infinite regions need to be linked to that bound. Do not delete the width-six proof or claim all H2 source dependencies removed yet.

The attached verify_square_joint.py was executed on the actual original tangent rows and genuine divided relations restricted to the joint sector; it uses the existing exact modular rank helpers, not guessed reduced coefficients. All nine base ranks, nine jet gains and all 55 evaluation prefixes passed over F_1009. These calculations are an independent regression, not the reason the symbolic proof holds. No Lean compilation or official acceptance in this package. 
