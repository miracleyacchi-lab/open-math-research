# Verification record: sharp conormal routing and all one-group d=1
Target Arxiv.0805.3777.isGenericRank_of_le_critical. M paper proof, C exact executed tests, P Lean candidates, original O. No official checker/submission. Start main 5efc38ab4b7b99a1b35b8dd79978610a8a2a5695, ledger a775bc865b96b1dbbd5fbdf262905d910e3cf172. Previous ConormalArmPackingArithmetic run47622912660/job145997813237 cancelled during build/kernel/audit; not success. New sharp root commit2c8f7d40403f1c37bec01f225184f95476f68629, run47625637831/job146006362209 pinned coverage passed, build/kernel/audit still in progress at check. Both new modules included at root commit54ac808771800c1b6e8a4bc9109882302210bff7, run47626007479 pending at check. Local Lean/lake unavailable, no Lean acceptance claimed. All 12 listed local artifacts read back with exact Git blob SHA match. Reproduce with Python3 and NumPy: OPENBLAS_NUM_THREADS=1 python square_check.py; python -u verify.py; python compare.py; OPENBLAS_NUM_THREADS=1 python -u line_poles.py. Exact modular elimination, two prime fields 1009 and 1013, no floating point rank. Square 14 witnesses per prime l=3..16, eps=1 all; relation-jet 5 per prime l=4..8, nullity m and derivative rank m. Rectangular block limit and actual 60 per prime, exterior eps=1 all; 4 original Jacobians per prime newly covered relative to previous conormal theorem. Line poles: 48 actual matrix formats per prime u=3..9, max(u,4)<=v<=12, delta=1/2 all; line rank equals v-1+min(u,v-1). Six original Jacobians per prime for d=1 all full. Arithmetic 354043 q1 0<d<=S-2 formats in previous range, sharp70428 vs prior6560, 63868 difference; u>=5 sharp70161 vs6398. Separately 71349 critical q1,d1 formats u<=60,v<=100, 71291 exceed coordinate-anchor bound; all satisfy new line-span budget. No finite reduction or novel individual rank count implied. Proofs are uniform within stated assumptions, not all q1,d>=2 or q>=2. Remaining: overlapping mark assignments for fractional remainder budgets and larger anchor sets at d>=2; grouped q>=2. Prior full archive not independently audited.

SHA256 (exact local bytes; all matched by Git blob on readback):
cd3e816ee04ba80e71a657dc5d860bc7d92092e0a2b6f500485e4aa52d73b51e  PROOF.md
01bd3302ed8bec53cd854b5cdcd6561b121f3f6865ac3da693c1fa5e8215a08a  SharpConormalRouting.lean
73ca70803cb10e9ec9c8c0cf767d2a4372ee80a34115fa113108d32fb8da786d  square_check.py
023bb5f5db7293614cd3c9aeb4b8189b059b4a859418e8b8298a0ff12fdd9b1f  square_check.log
bdc252f0ba50d340467ac5ec8204d9bbe3c1b528900437c1fda27aaca8b8e81c  verify.py
f35d37b4a23b257868c33ef20ee07322d2e9cdbd739ff8d3f65a4c5324409d1d  verify.log
f660d88885974647276bb99b03b898429690ad3dbd74c7715df52ab85d1fe25f  compare.py
41e1bb3c2a868f817265027d5579da6d69d317c29d559cabac7704db20e8d8be  compare.log
5430d85ccd27aa17742c355ed9d8ede64c42edfc428ff7c88fcc849e8791a20e  LINE_POLES.md
32c4335cfe9feebe8240aef74325d6eacbb2a513632573b0998705f60b0cd197  OneGroupLineArithmetic.lean
8f8a1ce19ac43cffc78da36904e0cb6699a47d54158256fd8b80ad1fea658239  line_poles.py
ab6a5da5ea857b791385f0e740478b9f027e309ca2afd9455b89d82d82a8fe9a  line_poles.log
