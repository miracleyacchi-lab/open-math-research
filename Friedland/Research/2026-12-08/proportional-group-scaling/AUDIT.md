# Exact execution record
2026-12-08 JST. Executed locally, no extrapolation. Commands:
- OPENBLAS_NUM_THREADS=1 python verify.py: 22 structured original cases, 1162 prefix ranks; GF1009,1013, all success.
- python color_audit.py: PASS 17754 equitable colorings; 1342 exact-size colorings.
- OPENBLAS_NUM_THREADS=1 python group_direct.py: SUCCESS 26 cases 62 exact prefixes; GF1009,1013, all success.
- OPENBLAS_NUM_THREADS=1 python frontier.py: 32 exploratory structured/unstructured cases all prefixes pass. Not proof of arbitrary Fourier batch.
- lean/lake absent locally; previous job146969126689 (run47916892466) built BalancedSatelliteArithmetic but root build failed due warnings-as-errors in two Erdos1052 modules; checker/audit skipped. No changes to Erdos modules.

Local SHA256 (remote proof condensed; other local scripts/logs in downloadable bundle):
cccd1c45f758f23c59bd250c127c19ff6d89d3bfcaf73167b51b15687342fa99  PROOF.md
398b7f19d4f0404e237efacb1a2bae04349e34f00513d6a5e2579bc099167c12  color_audit.py
120e2d6ec236c72e91278eb1855ee538e5f9d373575bd5aecad18f4b7c36fd38  frontier.py
deafaa3dcfbc9afa247cba3f48b27011a4298234754ab5def3bab93f6d8075a8  group_direct.py
4022b74e6a04ef7a2df27eb00de4f7de068aa7f112a9e2a81f9081bbeaf7baf0  verify.py
c27e284dd4c2c7c7b37ecbdc5d1641b1bc44b7e8bdea17464ef023dc59cd84bf  color_audit.log
a39cf0e87a2afafbbfb9f2ffba28f57788498a2b2418a4198927edc3f7298564  frontier.log
7399c6070e87bf48fa768fd4a98b84f1f48478bdf418f5351cc6bb4caa51339d  group_direct.log
1282b7206a7107da1d9f12ed9d606a55b246428120793027edf3dfde2e61d25e  verify.log
48edcd7b566d469ce1fb7166ce73818c0487d0bd0e463c7be1ace5e847115b57  EvenHalfSatelliteArithmetic.lean
