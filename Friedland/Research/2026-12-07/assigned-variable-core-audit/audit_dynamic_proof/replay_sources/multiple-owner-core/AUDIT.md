# Executed local tests
Commands: OPENBLAS_NUM_THREADS=1 python -u verify.py; python -u scan.py
GF(1009): 1248 cases passed; 1 initial rank failures/retries
GF(1013): 1248 cases passed; 0 initial rank failures/retries
{'total': 2606, 'one_owner': 1389, 'multi_owner': 1553, 'additional': 164, 'perfect': 0, 'added_perfect': 0}
First additional examples (a,m,r,h,k,perfect): (32,43,511,12,15,False), (34,36,424,12,16,False), (34,117,1750,15,16,False), (40,55,818,15,18,False).
Local original SHA256: verify.py 4057051d1f272019f783c72904ae08bef82e2ad95f477acfe264c14acdcb8e4f; scan.py 774614ff220b3254d6c35513999153be971dcc66292a844e5940922ec641f674; verify.log f5b0e7c2462e960e42668381925e7c72afd3ed2c7504cc4788e48c4bff3fa76a; scan.log c842a66fab6a9d64cbb4c48633214ade9addf8dee67e959a6d1233861a491c10; local longer PROOF.md 1732e185a90fed9c69c722565bcdf281a619f746fa7e87ccc602b7cea717826d; Lean 9b8f0ddb85fa46d1ceda4528c577c8a88d57600955797fdf6f60dcd1eb3b1ce7. Local Lean/lake absent, two arithmetic candidates only. No actual full geometry CI or official checker.
