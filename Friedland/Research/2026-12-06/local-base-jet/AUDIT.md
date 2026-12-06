# Exact audit 2026-12-06
Target Arxiv.0805.3777.isGenericRank_of_le_critical. Original O. Replay from this directory with Python 3, numpy, numba:
    OPENBLAS_NUM_THREADS=1 python verify.py
    OPENBLAS_NUM_THREADS=1 python jet.py
    OPENBLAS_NUM_THREADS=1 python direction.py
    OPENBLAS_NUM_THREADS=1 python literal.py

GF1009 and GF1013, fixed seeds recorded in code. No floating point rank decisions.
- verify.py: each prime 531 grouped base points on seven perfect formats, including q=1. All 531 have independent other n-1 gradients for sampled targets; all 526 q>=2 points have full common-base gradient rank; own selected quadratic nonzero at 525/526 and 526/526 q>=2 points respectively. Five q=1 points per prime fail common-base gradient rank and quadratic condition. These are local checks, not global base-locus classification.
- jet.py: per prime 26 formats, 6 perfect cubic certificates and 18 positive-slack quadratic certificates (24 q>=2 formats; all succeed first target attempt), direct generic-pencil rank full for 25/26. q=1 (3,4,5) full generic pencils but no local certificate in four attempts; excluded (3,3,3) rank 2/3 and no local certificate. 
- direction.py: per prime 310/310 chosen actual base points in 12 q>=2 formats certify rank by direction-only augmented matrix and exact solution w. Eight q=1 chosen points per prime uncertified. Across two primes 620/620 q>=2 witnesses, 16 q=1 failed searches, not a generic impossibility proof.
- literal.py: independently constructed actual full tangent matrices: per prime (5,8,8) 320/320; (6,8,11) 528/528; (6,9,13) 702/702; (5,14,17) 1190/1190; (5,12,14) 840/840; (3,4,5) 60/60; excluded (3,3,3) 26/27. Finite nonzero minors lift to C; failure in a finite field is not a disproof.
- No all-format nonvanishing theorem, no global base-locus proof, no literature novelty claim.
- Local lean/lake absent. Previous FullMarkPencilArithmetic run47606865637 job145947356021 completed success (pinned coverage, build, kernel, axiom audit). New LocalPencilJetArithmetic two ring identities only, root commit17675b607039083c3dbd9464227d5597774874c2, run47608002221 in progress at check. No official checker or old repo changes.

Exact locally executed code SHA256 and raw-log SHA256:
direction.py be404e782820d4c8a79a2800ec4c6861f4d2cc970502e0f871723f1489bcf882
jet.py 1ce9d3fb6b0e6f81177099f2ac4ee31eb6d7ede977ab848d689715af7050cb18
literal.py ff58bb28f4474c05d29989f9b4d3a68fb5ea32770b3d1dbfb0c90c215a44e710
verify.py bef27305f18067f130d2228234e175713fe7aad40686bd87aba3102a3ac10ff2
direction.log 60e58bed8c9511ae54dd4a580a3d9cb762abce4ffc5a7c307cf55edfa959a80f
jet.log 1ddb5f921a759a4a254f5921be9f628c2e637fa2382e45e1f87393955623f782
literal.log 9a5b1de362ac96704c5ae589997ef5f1a0a33f24247dbba94af503f3efbe47f6
verify.log 33dc262b6e9cc86d5d32c54445bbbe550164b86c087ac45639dc7884fb5ef9ce
PROOF.md 5c18b356563795e783176921d91bd8ec600df7b7a1a7e75718bf73e77bf61cc0
LocalPencilJetArithmetic.lean 8b740206b73bc81ea1535ff77d33d456dfc36f0c8654c618645e56c039461f05
Proof and four scripts, Lean module: read back and local Git blob hashes match after correcting two transcription formatting differences in proof and jet.py. Raw logs in local bundle.
