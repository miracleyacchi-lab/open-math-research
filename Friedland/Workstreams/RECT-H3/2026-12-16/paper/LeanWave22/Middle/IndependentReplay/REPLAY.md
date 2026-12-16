Release replay against compiled imports, Lean 4.33.1. The five modules
in terminal-kernel.log are downstream of the two frozen Wave22 packets:
checked-pure manifest SHA256 37a7de47c9e45684b0bf1863145427a6b7919c850a1d11177d838585fb148f83
checked-clip manifest SHA256 ae816fd5a844594726d3f27b18deb340c992011cb8200e4c9aabcfe359603f2d.

All twenty-one individual GridSpan theorems, the two exact remainder
statements and the clipping comparison are among the replayed
declarations. Other new modules passed normal Lean kernel compilation
and the associated axiom checks. Their separate replay is not claimed.
This checks against imports, not the official or a separate implementation.
