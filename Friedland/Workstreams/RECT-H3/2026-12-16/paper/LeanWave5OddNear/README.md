# Odd second layer: checked near-diagonal gate

Companion to LeanWave5, fixed at f8df5cc6d9c432c569d639cb6ffa68845a16d5e9. For strict formats with a≥5, E=L+2 and b=a+2v+1, if 2v²+v<a then the odd slack condition follows without any finite search. In particular b=a+1 and b=a+3 are both closed for every admissible c in this layer. This is a verified corollary of the existing slack gate, not a new independent region beyond its geometric coverage.

Compile OddNear.lean with the checked Wave5 OddSlack.lean plus the dependencies it imports; Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, -j1 -M3072 -DwarningAsError=true. The same exact residual still applies.
