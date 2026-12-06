# Exact audit
Start main 554b30253af155a6cd74cc064ed329ec7e448597, ledger e51c2ca1920c2b6e8a3befa8d97ce156ffcb5008. Read ledger latest sections, source pointer 10df24fcdb1eb7ac3d97c3a6226adbfb7c696128, verification/workflow/root, sharp and independent conormal proofs, and latest manual notes. Not entire archive independently re-proved.
Reproduce with Python and numpy: OPENBLAS_NUM_THREADS=1 python -u verify.py; OPENBLAS_NUM_THREADS=1 python -u base_sweep.py; python -u compare.py.
Base sweep 72 unordered shapes per prime, 144/144 exact. Actual mixed and pure extension 18 per prime (36/36 normalized limits and actual eps=1), plus 3 base checks per prime; original literal Jacobians (5,6,9) rank270 and (5,8,13) rank520, each both primes. Comparison 337067 sorted critical q1 cases u5..30,v<=60,2<=d<=S-2; old two conditions (sharp disjoint or shared-cross)74075, new DP92271, intersection70138, new-only22133, union96208. 3:2 alone adds3570 relative to those two conditions. Not a novelty count, not a finite-to-infinite inference beyond proven growth. No local Lean/lake. Lean arithmetic helpers only, unverified at publication. No official submission or old repo changes.
Exact local SHA256:
435d6798d1623c2fcb426b69aea94263044f0db27b488eee26d7108a96e227a3 verify.py
a7fb793fc00ee8a85f88fd6e92ca275aa8e62ac1e758e69451d7fe5f6cd948a8 verify.log
d4214bc9d953433d5bb9d1650b181aefcae4f001954e69ac9881b3defa8afeb9 base_sweep.py
59f4d1b2f5afbc829f8fe96619808388d2779645cb264d74601d0d4ed3845a57 base_sweep.log
8ecd1b38db8b08a6c5777b555a4a66cc63864168272505038af4b5491b4d86aa compare.py
ab6909bd3f65571921bff251ea8ba19c817c6b8b6f32df6979d05ce33398c3af compare.log
538780e7269b6d3f1d7867f3e615c972a7da677ba37f178c7d085c66d07a7cd8 FractionalArmGrowthArithmetic.lean
Local detailed PROOF.md SHA256 31b592824001ddf5c14b32660f8b808e4a5dbf75ac5bd6d6928bf6c2bfa0a6d8; repository proof is a concise equivalent, not same bytes. Three initially mistyped blob transcriptions corrected and all seven source/log/Lean Git blob hashes matched local git hash-object before publication.
