# V4 original all19 bridge: independent exact type/metadata audit (2039)

This is read-only mathematical/source audit, not Lean acceptance or a new rank calculation. Existing frozen local witness proofs remain indispensable.

## Frozen exact inputs

- FBV4ActualFiniteLayoutV3.lean SHA bb1b37592136cbf20123f2c51bf830c813b721f37d416e29cb1de5dcc001dbd0.
- v24_last3_original.json SHA fbb98e75321760263c14ddcbe185b82a8ee16e3041beec1d52339dd483ab3858.
- All 19 literal layout spec entries match original JSON a,sender,dst,same, sender/receiver full radial row counts a*width-height, and physical free columns (a-6)*(src.width-src.marked).
- Three actual formats (25,25,125;452), (25,25,124;451), (27,27,154;545), exact ceil expected ranks; 6 fixed marks plus ordinary product labels sums r, block widths sum b, heights sum E.
- Independently enumerated arithmetic layout dispatch of all 7²+7²+9²=179 actual ordered pairs; 179/179 exactly match literal original pair spec. Multiplicities by ID:
  0:12, 1:60, 2:6, 3:6, 4:1, 5:6, 6:6, 7:1, 8:6, 9:30, 10:12, 11:6, 12:12, 13:2, 14:2, 15:2, 16:6, 17:2, 18:1.
  This is only shape and indexing arithmetic. NO rank, candidate residual, or new local witness check.

## Exact local type roster

Every named source theorem's explicit conclusion has precisely V4LocalWitness p, where V4LocalWitness p := ∃ D:V4LocalFactors p, Function.Surjective (augmentMatrix (v4localA p D) (v4localB p D) (v4localCorr p D)).mulVec. No stronger or synthetic witness type substituted.

| ID | source theorem (namespace RectangularH3.FBOriginalV24, subnamespace for packed/02) | physical source |
|---|---|---|
|0|V4Pair00LocalBridge.actual_pair00_local|frozen fixed marked-marked selected inverse|
|1|V4Pair01LocalBridge.actual_pair01_local|frozen fixed marked-marked selected inverse|
|2|V4Pair02LocalBridge.actual_pair02_local|accepted FBPair02Lift.pair02Complex|
|3|v4_local_pair3_distinct|actual singleton sender distinct|
|4|v4_local_pair4_same|actual same singleton|
|5|v4_local_pair5_marked_singleton|actual marked singleton private/group solve|
|6|v4_local_pair6_free|actual singleton free|
|7|v4_local_pair7_same|actual same singleton|
|8|V4Pair08LocalBridge.actual_pair08_local|frozen fixed marked-marked selected inverse|
|9|V4Pair09LocalBridge.actual_pair09_local|frozen fixed marked-marked selected inverse|
|10|v4_local_pair10_marked_singleton|actual marked singleton g=3|
|11|v4_local_pair11_marked_singleton|actual marked singleton g=4|
|12|v4_local_pair12_distinct|actual singleton distinct|
|13|v4_local_pair13_same|actual same singleton|
|14|v4_local_pair14_distinct|actual singleton distinct|
|15|v4_local_pair15_distinct|actual singleton distinct|
|16|v4_local_pair16_distinct|actual singleton distinct|
|17|v4_local_pair17_distinct|actual singleton distinct|
|18|v4_local_pair18_same|actual same singleton|

For fixed selected certificates 0,1,8,9 and accepted pair02, each bridge explicitly chooses actual factor data, exact read identities Aint/Bint/Cint over ℂ, genuine physical selected labels, and uses v4_selected_into_full_ambient with original ComplexAugmented proof. Does not recompute or assume independent copies of repeated columns. The original four packed proofs still need strict/type/K.

## Mathematical physical mapping independent PASS, conditional on true local inputs

- Local free source labels are actual nonmarked A/B complement coordinates; local radial receiver rows are ordinary product rows and the true fixed receiver mark when present. Same indicated source/receiver block requires literal D.sameX/Y equality, and the sample lift verifies both local index reads; distinct blocks impose assignments on disjoint actual label blocks.
- Actual row slice v4PairRows is an Equiv from local source ordinary x all receiver target cells, not merely injection into a reduced row family. Flattening read is exact Fin quotient/remainder in receiver B width.
- v4_pair_local_into_actual_slice reads the actual free/receiver radial columns and all four allowed physical correction types: ordinary B, ordinary A only same source/receiver block, private B, private A only actual receiver mark owner. Real marked products preserved. The selected-into-full/ambient slice proof adds coinciding columns through actual coefficient summation.
- Global ambient columns have exactly their actual source/receiver tag because B-factor supports are literal. Common-open argument combines all 179 actual slice minors with separate true full radial rank from original coordinate sample. No synthetic radial augmentation.
- actual_physical_record_slope uses physicalCellEquiv partition fixed/record/free cells; negative private motion sign exact, actual G fixed marks zero, desired gRec and ordinary radial gRad all from the same global ambient solve. Actual completed radial+complement frame rational path is coherent in FBActualAmbientOrbitFinalV2; shared crossings remain literal, no independent raw label directions.
- Final v4_actual_orbit_from_local_witnesses then uses one common actual factor sample; v4_poly_orbit_from_local_witnesses applies accepted qrNumericalOrbit_to_poly2039. Ultimate exact three original offers are the literal types consumed by ACTUAL accepted FiniteV4GeometryFromOrbit2039V5.

## Mandatory import convergence (confirmed by floor lane)

All existing local bridge sources initially imported FBV4LocalOriginalTemplateV2_2039; V3 changes ONLY its layout import FBV4ActualFiniteLayoutV2→V3, retains same FQNs. Combining both V2/V3 in one final import graph would duplicate original declarations. Floor confirms existing gen_fb_import_adapt_exact.py checks original source SHA and ALL nonimport lines unchanged before versioned import-only consumer update. Canonical accepted final template/global chain must use one template/layout version across all19 and local subfamily bridges. Do not mix both. No new witnesses or changed geometry allowed.

Overall audit: exact types/metadata/physical mapping pass within stated conditional mathematical scope. No new Lean or original rank computation; actual all19 local witness and all global dependencies remain required strict/type/K.
