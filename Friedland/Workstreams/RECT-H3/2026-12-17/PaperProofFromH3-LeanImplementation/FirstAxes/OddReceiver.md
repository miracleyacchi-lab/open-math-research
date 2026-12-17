# SIX_ONE odd recipient: exact original polynomial-bin path

The odd recipient has local (d=1), (p=M), and (ellin{6,7}).
The allocation in SIX_ONE gives (K+3le p), (pge2ell), and (2ple Kell).
In particular the new cubic-root regime does not occur. More simply, with
two bins the exponent cost bound (K+d=K+1le p=M) already allows G49A §1
without the later consecutive-overlap refinement G52B.

* `SixOneOddGate132` expresses the arithmetic assertions at the literal
  odd recipient, consuming the previously verified fixed six-row allocation.
* `SixOneBinExact132` formalizes the exact G49A §1.1 algebra: the polynomial-part
  shift and coefficient-extraction equations imply the moment formula and
  the precise power divided-difference coefficient window. The off-diagonal
  divided difference is genuine, and its diagonal completion is shown explicitly.

This does **not** prove the cyclic H-matrix bin rank, nor the realizability of
the abstract polynomial-part shift and coefficient extraction by a Vandermonde
basis (the next calls in the pinned proof). It also does not infer a rank result
from the receiver budget. No global SIX_ONE or GridSpan conclusion is claimed.
Every checked item has a separate strict compile log, independent kernel replay,
and measured times/memory. Run `bash run.sh SixOneOddGate132 SixOneBinExact132`
with the previous `SixOneAllocation131` cache and the pinned Lean/Mathlib tools.
