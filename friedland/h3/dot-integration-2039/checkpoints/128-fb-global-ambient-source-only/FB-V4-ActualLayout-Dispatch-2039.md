# Literal V.4 affine-chart layout and 19 ordered-pair dispatch

This identifies the exact finite producer needed by `fbActualOrbit_of_affineData2039`, not a new rank search, not a Lean verdict. Source is frozen `v24_last3_original.json` SHA fbb98e75321760263c14ddcbe185b82a8ee16e3041beec1d52339dd483ab3858 and its original pair witnesses. The three actual formats and chosen mark layout are:

| a,b,c;r | E | B blocks | quotient heights | ordinary labels per block | fixed marks |
| --- | ---: | --- | --- | --- | --- |
|25,25,125;452|173|4×6,1|28×6,5|71×6,20|one per width4 block|
|25,25,124;451|174|4×6,1|28×6,6|71×6,19|one per width4 block|
|27,27,154;545|184|4×6,1,1,1|29×6,3,3,4|78×6,24,24,23|one per width4 block|

Label every physical block j with the genuine consecutive B coordinates
4j..4j+3 for j<6, then singleton coordinate 24+(j−6). In each width4 block the fixed product mark is A coordinate j, B coordinate 4j (actual basis pure). Choose radial label order (ordinary labels in each block, then its own unique fixed mark), then one bijection to Fin r. Six fixed marks define actual `Fin 6 ↪ Fin r`. Marks are frozen through the entire rational chart; their A/B velocities zero. The exact record categories are `HighRealRows2227 (Fin 6) (Fin (a−6)) (Fin (b−6))` with unmarked A coordinates 6..a−1 and unmarked B coordinates the complement of {0,4,8,12,16,20}. Thus each of the ab actual product cells is exactly one marked radial, one original record cell (private or offdiagonal shared), or free. The free cells of a source block of width m, mark indicator s, are `(a−6)×(m−s)`, not independent copies across receivers.

Dispatch by source/receiver block type `(m,g,s)` and real same-block flag:

| a | source | receiver | same | frozen pair ID |
|---:|---|---|:---:|---:|
|25|(4,28,1)|(4,28,1)|yes|0|
|25|(4,28,1)|(4,28,1)|no|1|
|25|(4,28,1)|(1,5,0)|no|2|
|25|(1,5,0)|(4,28,1)|no|3|
|25|(1,5,0)|(1,5,0)|yes|4|
|25|(4,28,1)|(1,6,0)|no|5|
|25|(1,6,0)|(4,28,1)|no|6|
|25|(1,6,0)|(1,6,0)|yes|7|
|27|(4,29,1)|(4,29,1)|yes|8|
|27|(4,29,1)|(4,29,1)|no|9|
|27|(4,29,1)|(1,3,0)|no|10|
|27|(4,29,1)|(1,4,0)|no|11|
|27|(1,3,0)|(4,29,1)|no|12|
|27|(1,3,0)|(1,3,0)|yes|13|
|27|(1,3,0)|(1,3,0)|no|14|
|27|(1,3,0)|(1,4,0)|no|15|
|27|(1,4,0)|(4,29,1)|no|16|
|27|(1,4,0)|(1,3,0)|no|17|
|27|(1,4,0)|(1,4,0)|yes|18|

This exhausts 7²+7²+9²=179 ordered pairs. Distinct width4 block pairs relabel actual marked A coordinates: receiver mark to 0, source mark to 1; same block receiver/source mark to 0. For a marked source/singleton receiver relabel source mark to 0. For singleton source/marked receiver relabel receiver mark to 0. Every relabeling permutes only first six A coordinates and fixes all tail coordinates. The actual local source ordinary factor variables are those of that block; same flags use one actual set. Exact radial ranks include fixed marks. Polynomial evaluation at local witnesses extends by arbitrary assignments on other actual blocks. `common_polynomial_surjective` already kernel-accepted gives all 179 local maps and all true block radial maps at one common ordinary-factor assignment. No reuse of witness coordinate matrices across incompatible pairs is required.

For each receiver choose actual quotient F_t with kernel exactly its full radial product span. Choose ordinary radial basis complement by genuine ambient coordinate columns. Assemble F0 into direct sum by actual B-block supports and E identification. Each local augmented solve yields free G columns, B-velocities of ordinary source labels, A-velocities only in same block, and negative private row arm velocities at precisely the source/receiver support tags. Use `FBGlobalSlopeAssemblyV2`, `FBPhysicalDirectionSupportV2`, `FBPhysicalDirectionValueV2`, `FBPhysicalDirectionSumV2`, `FBFullPrivateExtensionV2`, and `FBLocalLabelEmbedding` candidates to combine without coefficient collisions. In ambient cell coordinates G=0 on fixed mark cells, G=s−F0 W on literal record cells, and the actual solved free columns elsewhere. At base, each record representative is its literal coordinate vector; private direction initial constants provide those vectors, shared products are actual fixed-mark crosses. Exactly the same X0,Y0,DX0,DY0,F0 and complement C0 are used for every requested slope.

The resulting `FBActualCurveData` is indexed by one ambient coordinate equivalence e:(Fin a×Fin b)≃(Fin r⊕Fin E), with actual literal M0,M1,M2 and P0,P1,P2 from `FBConstructActualPhysicalChart2039`. All four nontrivial affine-data obligations are direct: invertible M0, invertible quotient on its complement, F0*M0 zero on radial columns, G*M0+F0*M1 zero there by local residual equations. Record P0=literal coordinate representatives; P1=actual private arm motions with zero shared change. All desired slopes hold F0*P1+G*P0=s. This is the exact remaining all-q producer route; no common-dx stronger alias assumption. There is no adopted all-q or whole V.4/FB theorem until the source and actual pair checks and final exact type/kernel checks pass.
