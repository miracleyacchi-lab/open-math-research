# Exact verification
Primes100003,100019, integer modular elimination, fixed seeds, no rank-dependent retries. Initial overly broad scan timed out after its first16 paired controls; one streaming command rejected before execution. Bounded replay and high_owner.py completed; incomplete sweeps not counted.

replay.log:
paired leading+finite eta 16 rows 320
supported K 50 literal original partial tangent 4
three-owner interior 40
H2/H3 arithmetic: 20000 checks
d17 H3 arithmetic 10000 checks
divisibility scan b<=1000: {'div3': 2867, 'already perfect': 876, 'nonperfect not div2': 342, 'l=1': 17, 'l=2 even': 12, 'l=2 odd': 8, 'interior': 305}

high_owner.log:
high-owner shared pair leading and finite-eta checks 12
high-owner reduced 370 literal original 101 exception controls 2

Exception intentionally has reduced rank1 and original rank26, not a full-rank claim. Literal original partial-arm matrices use the same factors as reduced systems, including actual high-owner B arm. Large d5/d17 global families checked arithmetically, not giant Jacobians; symbolic proofs establish infinite cases. No all-history priority or coverage count.

Exact executed scripts/logs: friedland_shared_receiver_20261212.zip, CRC checked, SHA256 afccdb078999395ec3da22b7074420f28aa5d8b00e9fde7bf1ff3b89b155d663.
check.py 99160043236631702f57191f15878855efb0d34fa837979bcc6cf42cf0070170
high_owner.py ea2c6489f20e9a9c1c21f6b07174b107cec654ffdb634e6f756710deef3e7d77
replay.py 2014360ecb3f076b958eea74654b71d77803536908a5634a36b7e3678a194fd8
replay.log a89c3716d8b9506bf7344b686515434eed362aa5f57beadc95cd46a8bf387b34
high_owner.log 26b2c22258a74781fd1e18910a290da6dac5d4f842975629650df6b41ad4fdfd
Run python replay.py and python high_owner.py in extracted archive with NumPy, not check.py's overbroad initial main. Compact arithmetic.py transcribes arithmetic tests, not separately run after repo packaging. No Lean or official checker/submission, no full local checkout/whole-repo guards. New route and text byte budgets, additive diff and expected-head nonforce update checked.
