# CENTERED: automatic physical vacancy completion

Theorem grid_of_unguarded_partial_books (CenteredFill148.lean) proves
GridSpan from a partial original slot map, the occupied load bound at
each slot, and the total capacity budget. The only raw labels used for
padding belong to inactive exterior donors and have no initial slot.
An explicit EMPTY condition enforces the latter, and every active
assignment is preserved. The missing-slot injection uses actual labels
from the given connected roster; no extra tangent label and no duplicate
placement is manufactured. A cardinality equality proves every slot is
completely filled. All geometric ranks and shared configuration data are
then constructed using the existing GridSpan chain.

This theorem works for arbitrarily many reserved donors, not just a
new numerical example. The input is a partial slot assignment satisfying
the real load bound, not sufficient proof that any proposed paired mask
always satisfies it. It does not complete the full CENTERED branch or
official H3. No large finite test was run.

Pinned research revision: 2117b20158b2beeddd07840bb55528ef135f343a.
CenteredExterior110.lean (LeanWave93) is reused unchanged; its readback
was compared byte for byte and compiled because no preexisting object was
available here. CenteredTally137 (LeanWave109) and the previously compiled
analytic objects are reused without rechecking. Set H3ROOT to the
directory holding lean/ and mathlib/. Set H3BASE and H3CENTERED as
in the existing CENTERED verification; the latter must also include the
checked objects through CenteredTally137. First load the unchanged
CenteredExterior110 as found in the pinned commit, then replay
CenteredVacancies147 and CenteredFill148 with run.sh. Use a scratch copy
so these logs remain immutable. Compiler: Lean 4.33.1, matching Mathlib.
The full stage logs and standard-only axiom audit are beside the code.
