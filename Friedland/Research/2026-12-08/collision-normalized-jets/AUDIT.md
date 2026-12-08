# Executed audit, 2026-12-08
Local Lean/lake absent. Candidate module only; CI pending at write. Prior run 47982310198 job 147194299936 confirmed completed/success, including build/kernel/axiom step. Start head 68f9cdafde42f7a84525252381d75ca4fa8e2e52; source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read workflow/verification and latest ledger, including parallel linear-surplus and attainable-kernel work. Exact local SHA256:
28219e2a91c30d970be9472d55a079a9fbf380e9cb2eb3db9ace86ac1953876b PROOF.md (full local; remote condensed)
799d46321cedf43243a453579cb4af30da13a92eec551a1f93cf107aaf2ad1a9 verify.py
d6c037eebab77bf1051f08c316a416a1afe85ce49ed054f4f4dcb28ce7a72c5f verify.log
f1129796242a8c5eba854ac8e5be4640b5a61075438da456906667563fe5572c larger.log
5ad31b927f86f23f0385d4efa6c0ec8a263f49d310f9ce6e175fe8b65ae09dc9 direct.log
e4aaeae5b89829ff9c9bbb87f5d4785f5a7840bd413f45f824e05b2f279be44a valuation.py
2d2f1de1e10dbe0e950d2a1df8bed7589ec9134b14107a77c11e4b5bf3c09c8a valuation.log
5df4814d8b3dbdeb3e74729aa9d5dce44e3ba5ef1f5ba3380bbd860d5c2cfa7c CollisionDifference.lean

Commands:
OPENBLAS_NUM_THREADS=1 python -u verify.py --groups 1 3 5 --primes 1009 1013
OPENBLAS_NUM_THREADS=1 python -u verify.py --groups 7 --primes 1009
OPENBLAS_NUM_THREADS=1 python -u verify.py --groups 1 3 --primes 1009 --direct
OPENBLAS_NUM_THREADS=1 python -u valuation.py

All below are executed output (combined logs, not a separately executed run).
p=1009 G=1 format=5x6x6 r=12 special=[4, 8] limits=[2, 8] jet=10/10 exact cross rows=2
p=1009 G=3 format=11x12x12 r=48 special=[4, 4, 4, 16] limits=[2, 2, 2, 16] jet=22/22 exact cross rows=6
p=1009 G=5 format=17x18x18 r=108 special=[4, 4, 4, 4, 4, 24] limits=[2, 2, 2, 2, 2, 24] jet=34/34 exact cross rows=10
p=1013 G=1 format=5x6x6 r=12 special=[4, 8] limits=[2, 8] jet=10/10 exact cross rows=2
p=1013 G=3 format=11x12x12 r=48 special=[4, 4, 4, 16] limits=[2, 2, 2, 16] jet=22/22 exact cross rows=6
p=1013 G=5 format=17x18x18 r=108 special=[4, 4, 4, 4, 4, 24] limits=[2, 2, 2, 2, 2, 24] jet=34/34 exact cross rows=10
p=1009 G=7 format=23x24x24 r=192 special=[4, 4, 4, 4, 4, 4, 4, 32] limits=[2, 2, 2, 2, 2, 2, 2, 32] jet=46/46 exact cross rows=14
p=1009 G=1 format=5x6x6 r=12 special=[4, 8] limits=[2, 8] jet=10/10 exact cross rows=2
direct p=1009 G=1 no quotient: special=178/180, jet=180/180, tau1=180/180
p=1009 G=3 format=11x12x12 r=48 special=[4, 4, 4, 16] limits=[2, 2, 2, 16] jet=22/22 exact cross rows=6
direct p=1009 G=3 no quotient: special=1578/1584, jet=1584/1584, tau1=1584/1584
p=1009 fmt=(5, 6, 6) r=12 clusters=[2, 2] q=4 special=116/120 jet=120/120 tau1=120/120 identity=6/6 leading=778
p=1009 fmt=(5, 6, 6) r=12 clusters=[3] q=6 special=114/120 jet=120/120 tau1=120/120 identity=6/6 leading=496
p=1009 fmt=(5, 6, 6) r=12 clusters=[4] q=12 special=104/120 jet=116/120 tau1=120/120 identity=6/6 leading=0
p=1009 fmt=(5, 6, 6) r=12 clusters=[3, 3] q=12 special=108/120 jet=120/120 tau1=120/120 identity=6/6 leading=503
p=1009 fmt=(5, 6, 6) r=12 clusters=[5, 5] q=40 special=68/120 jet=108/120 tau1=120/120 identity=6/6 leading=0
p=1009 fmt=(3, 5, 5) r=7 clusters=[2] q=2 special=53/54 jet=53/54 tau1=53/54 rectangular
p=1009 fmt=(3, 5, 6) r=8 clusters=[2, 3] q=8 special=64/66 jet=66/66 tau1=66/66 rectangular
p=1009 fmt=(4, 5, 6) r=10 clusters=[2, 2, 3] q=10 special=79/80 jet=80/80 tau1=80/80 rectangular
p=1009 fmt=(6, 7, 9) r=19 clusters=[3, 3] q=12 special=254/264 jet=264/264 tau1=264/264 rectangular
p=1013 fmt=(5, 6, 6) r=12 clusters=[2, 2] q=4 special=116/120 jet=120/120 tau1=120/120 identity=6/6 leading=554
p=1013 fmt=(5, 6, 6) r=12 clusters=[3] q=6 special=114/120 jet=120/120 tau1=120/120 identity=6/6 leading=597
p=1013 fmt=(5, 6, 6) r=12 clusters=[4] q=12 special=104/120 jet=116/120 tau1=120/120 identity=6/6 leading=0
p=1013 fmt=(5, 6, 6) r=12 clusters=[3, 3] q=12 special=108/120 jet=120/120 tau1=120/120 identity=6/6 leading=26
p=1013 fmt=(5, 6, 6) r=12 clusters=[5, 5] q=40 special=68/120 jet=108/120 tau1=120/120 identity=6/6 leading=0
p=1013 fmt=(3, 5, 5) r=7 clusters=[2] q=2 special=53/54 jet=53/54 tau1=53/54 rectangular
p=1013 fmt=(3, 5, 6) r=8 clusters=[2, 3] q=8 special=64/66 jet=66/66 tau1=66/66 rectangular
p=1013 fmt=(4, 5, 6) r=10 clusters=[2, 2, 3] q=10 special=79/80 jet=80/80 tau1=80/80 rectangular
p=1013 fmt=(6, 7, 9) r=19 clusters=[3, 3] q=12 special=254/264 jet=264/264 tau1=264/264 rectangular
