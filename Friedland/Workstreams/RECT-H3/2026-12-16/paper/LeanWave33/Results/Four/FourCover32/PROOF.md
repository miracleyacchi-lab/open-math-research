# From endpoints to all coefficients

Assume a positive number of bins with cuts a_j in the k columns,
starting at zero and ending at k−1. For a coordinate p, inspect the
last interval up to an endpoint ≥p. If the preceding endpoint is ≤p
then p belongs to this closed interval; otherwise shorten the sequence
and repeat. Hence every coordinate lies between successive endpoints,
without assumptions of strict monotonicity or non-overlap.

Apply PairedTransport.endpoints to the vectors X at these cuts. Given
the precise local cut and endpoint implications and a terminal tail test,
both endpoint vectors of every bin vanish. A local implication that this
forces zero coefficients throughout that bin now kills every column.
Repeated cuts are permitted throughout. The statement is parametric in
the coefficient type and zero predicate. This isolates the remaining
local interpolation problem without a separate global coverage lemma.
