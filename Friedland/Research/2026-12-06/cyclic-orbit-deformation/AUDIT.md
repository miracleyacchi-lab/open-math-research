# Executed audit 2026-12-06 JST
Status: mathematical reductions M; modular checks C; arithmetic Lean P until exact CI. Original conjecture O.
- verify.py, seed 6120607: 16 formats (two known excluded controls) times two genuine cyclic baselines; 32 exact baseline rank comparisons, 32 first-order map/transpose comparisons, 32 literal perturbed Jacobians. 28/28 target-scope literal Jacobians full at epsilon=1; 22/28 first-order injective incl one already-full (21 nontrivial). All 14 AP-best-of-25 target baselines first-order injective, incl one zero deficiency. AP selection minimizes BASE nullity only. Mixed-radix 5cube,8cube,5x8x9 first-order gain zero despite actual epsilon=1 full. Known excluded 3cube/3x5x5 literal rank 26/27,74/75. Independent literal derivative comparisons via (J(1)-J(-1))/2 12/12 (N<=216). Common invisible spaces checked 32 configs; nontrivial rank gaps can persist even with common kernel zero. All 502 nonzero single shifts checked in 32 configurations; 10 nontrivial configurations have a full single shift. A larger equal-step exploration timed out after four printed cases; no general claim from those trials. Actual full-rank modular witnesses transfer by integer minor. No base-rank-stability assumption for lift of first-order witness alone.
- Previous edge round recovered: 44 finite complementary formats each in GF1009 and GF1013, 88/88 literal J and edge comparisons full, 10 relaxed/actual controls, 756 colored graph feasibility checks (316 realizable,440 obstructed), independent short-cycle controls PASS. Original prior code reproduced with identical seeds and a faster exact modular row elimination. Two-column relaxation full, one-per-edge max is min(M,Kd), not full when M<Kd. No universal actual lift.
- Replay main exact code: python verify.py. Extended local package includes shift.py, hessian.py, edge_lift_previous.py, recover.py (Numba), all logs, full proof, Lean and SHA256 manifest. Commands: python shift.py; python hessian.py; python recover.py. The following are SHA256 of executed local sources and logs (remote verify.py and Lean byte-identical; concise remote proof distinct).
PROOF.md 6bd509a895fd849664d93b689ccebe5558de29dc3a19ea737dbcd93ec813aaf9
verify.py a3b9b485dda13940252fd473ae58dbf303a307d552c6b1b862c322d99f7d1014
verify.log 974e821b666175e92d32c302cd29e67fe9e12fe2ec5cbc954135fed8bd8b56dd
shift.py 455aab23ad2759c53e09decdc4935a4bc98ef7ab5db80027c47b11da5d44e898
shift.log 13827a278097b8bcd9f84385d40de89a31cf1a047385d8b3de7d1cf4bf2e7f82
hessian.py 6479790fe82e891eebb4855160036968d647511cf3c01bd43e60a497949a49c3
hessian.log cb344fd3a53b8e3e0c40be5020cdc7c3cbde94c18822e7a47ee965c62c2829d8
edge_lift_previous.py 7b6520a03b7fe8685cb8a946f605eee928c2f3f9c9d97266741418c36ea55807
recover.py 3f52a938ace9443bf8bd1b033846c7e972511e8820960baa88382d229bb0ed4b
recover.log 913b5e4e782f5ca940b95eb41105246dae898d7288163fc127d1cd6c594429ee
CyclicOrbitDeficitArithmetic.lean 4bb6a88f85ced32534634173badbf65e026d8b6466c52e13a302ca4b770ef168
No local lean/lake, no official checker, no old repository writes. No literature novelty claim.
