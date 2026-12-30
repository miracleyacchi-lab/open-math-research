# a=7 all square widths: exact 13-shape residual integration, author and independent certificate PASS

30 December 2026. Actual mathematical proof, now independently accepted by root on all 18 residual selected minors. Every unbounded square branch is already independently accepted. No statement about strict b<c, generic rank beyond square, or Lean.

## 1. Complete proof DAG before finite witnesses
- AOP-OddSquare-PureCore-ModuloTrueReceiverTangents-SharperExplicitThreshold.md, root PASS, initially gave even b>=72 and odd b>=85.
- AOP-A7-EvenSquare-ThreeStandingZeroRelations-ThreeCoreDirections-ActualAllRanksFrom28.md, root independent literal GF1009 replay rank56 determinant640 and physical packing PASS, even b>=28.
- AOP-A7-Squares-FixedRank-AllN-And-SmallUpperThreeDirection-Addendum.md, root independent exact width3 replay rank42 determinant726 and all-N/upper geometry PASS. Gives all even b>=18, all odd b>=23. At b12,14,16 and b17,19,21 actual floors already proved by fixed-r lower independence. Remaining precise square shapes b=7,8,9,10,11,12,13,14,15,16,17,19,21.

## 2. One-shot exact literal finite residual evidence
One actual normalized mark tuple per b, with integer coordinates in [1,250], first coordinate1 in each factor, characteristic-zero tangent matrix entries integer. For each pure mark x tensor y tensor z, columns are radial x tensor y tensor z, x-direction e_i tensor y tensor z for i=1..a-1, y-direction x tensor e_j tensor z for j=1..b-1, z-direction x tensor y tensor e_k for k=1..c-1. These D=a+b+c-2 columns are the exact affine Segre tangent basis: radial plus e_i variations span full factor directional arms because each first coordinate is1. No auxiliary quotient or compression. Row coordinate order (i*b+j)*c+k, mark columns consecutive in the displayed order.

Exact raw files AOP-A7-Square-FiniteResidual-B{b}-ActualGF251.json contain literal marks and each targeted minor's selected original row indices in pivot order and column indices in pivot order; pivotProduct is determinant of this selected square minor in those orders modulo prime251. No need regenerate marks. Manifest AOP-A7-Square-FiniteResidual-ActualGF251-Manifest.json inventories source files and sizes.
    
| b | floor r | ceil R | targeted minor ranks and residues (mod251) |
|---|---:|---:|---|
|7|18|19|lower342 det89; upper343 det37|
|8|21|22|lower441 det194; upper448 det185|
|9|24|25|lower552 det128; upper567 det116|
|10|28|28|perfect700 det115|
|11|31|32|lower837 det111; upper847 det176|
|12|34|35|upper1008 det64|
|13|38|39|lower1178 det38; upper1183 det62|
|14|41|42|upper1372 det37|
|15|45|45|perfect1575 det229|
|16|48|49|upper1792 det185|
|17|51|52|upper2023 det129|
|19|58|59|upper2527 det51|
|21|65|66|upper3087 det186|

All 18 targeted critical minors PASS first deterministic mark tuple each, no repeat needed. Missing lower at six upper-only shapes is NOT inferred from ceiling; preceding all-N rank theorem supplies the exact floor independently. Both perfect cases use full expected dimension once. Raw stored after each execution and manifest read-back.

Author executable AOP-A7-Square-FiniteResidual-ActualTangent-GF251-BlockedExact.py uses NumPy modular panel elimination. Despite array dtype float64, every finite field operation is exact integer arithmetic: all entries residues 0..250; block products at most48*250²=3,000,000, far below 2^53, all integer additions/multiplications exactly representable, modular reduction on small integral values. Each panel's row permutation tracks selected original rows and pivot columns; row elimination subtracts multiples of earlier pivot rows, so nonzero pivot product is determinant in selected row order. Direct independent root reconstruction and alternate selected-minor block inverse Schur replay PASS on all 18 on 30 December, native log SHA256 0fc71edff6165b945984db3a22ccb527310dae261c41e080bb2e6215a98f93b7. Because selected integer minor determinant nonzero mod prime251, actual determinant nonzero over Q and C. Hence actual expected tangent rank on nonempty open in physical mark tuple; no random probability claim.

## 3. Final exact implication after independent replay
At each square b, independent true floor tangent spaces and full true ceiling spans (coincident perfect case) imply expected rank for all r by subcollection and extension monotonicity. Together with the previously independently accepted unbounded square branches, these 13 residual shapes exhaust every integer b=c>=7 for a=7. Strict off-square ceiling remains previous separately pinned PAPER proof; this square result uses actual independent lower and upper proofs, not that strict PAPER ceiling. No Lean acceptance claimed.
