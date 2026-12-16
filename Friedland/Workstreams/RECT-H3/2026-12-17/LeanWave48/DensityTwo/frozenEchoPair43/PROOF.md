# Checked modules

## The two base axes: a = 25,26, E = 2L + 1

**Lean compilation.** The terminal `Splice.unit_pair` supplies
`GridSpan a b c (expected a b c)` whenever `Strict a b c`,
`25 ≤ a ≤ 26`, and `deficit a b c = 2 * L a b + 1`.
There are no lower bounds on b or c beyond strict admissibility.
`unit_pair_span` uses that same grid witness as a complex witness;
there is no change to the critical number of points.

The two finite matrix tickets for a=26 give certified seeds of
widths 37 and 38. The unbounded-width theorem `Ticket.redeem` grows
each by 2T for every T ≥ 2. For any q ≥ 41, either
q = 37 + 2T or q = 38 + 2T with T ≥ 2. This proves `line26`.
`Invoice.upright` is reused at s = 24, so the tower is connected to
the actual tangent grid and not merely to the dimension budget.
The a=25 branch reuses `unit25` without repeating either proof.
The project imports, source digests and topological order are in
LOCAL_DAG.json. For Unit25, the additive repairEchoUnit41 inventory
is authoritative: use Wave7 PacketBinMoments and PacketBinExtract.

**Open.** This covers both complete base-axis slices. It is neither
the all-a two-row insertion proof nor coverage of every deficit.
Independent kernel replay and official checks are separate.

## Exact restoration, no clobber

First use the restoration utility in `repairEchoUnit41` to reconstruct
the 263 corrected sources from the Git pin, the WideFleet40 supplement,
the two bridge modules and the unchanged Unit25 packet. Into the fresh
flat directory, add the single .lean file from `frozenEchoThird41` and the three new .lean files in this packet. No name
overlaps an existing source. With the directory as the working
directory, `sha256sum --quiet -c /path/to/this/LOCAL_CLOSURE.sha256`
checks all 267 names. Its line order is topological, including the
two Wave7 packet sources. The three new modules in ORDER follow the accepted q=37 ticket.
Rows39 checks conditions one through eight. Chain39 verifies the
bounded packed inverse and completes the ticket against those same
coefficient arrays. Unit26J41 then uses both tickets.
