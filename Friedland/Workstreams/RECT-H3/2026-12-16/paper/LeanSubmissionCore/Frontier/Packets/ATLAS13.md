# Lower seam, first-axis shard 13

The source interval is exactly 13 ≤ b ≤ 64, b+16 ≤ c ≤ 2b+16.
These are strict H3 triples: b+16>b; 2b+16<12(b−1) since b≥13.
The offset c−b−16 ranges from 0 through b. A one bit in `mask b`
means that this route leaves that offset out. No one bit is interpreted
as a counterexample.

Kernel results: 2,054 source keys, 173 divisible (including the earlier
two-receiver special keys on this axis), 1,244 shifted, 637 omissions.
Every shifted key is tested for every label group by Shift.check. The
proof of Thirteen.covered uses Shift.gate for precisely this branch and
lower_divisible_complete on the divisible branch. Thirteen.lower_iff_remaining
reduces this axis' complete lower box to the masked remainder. This count
is not an assertion of disjointness from unrelated grids or a count of
new cases of the original paper.

## Replay

Use the existing Lean version and the preceding packet modules. Compile
PacketAtlas13, PacketAtlas13Mask, PacketAtlas13B13, B33, B44, B55 (each
with the same PacketAtlas13 prefix), then PacketAtlas13Grid. The four
independent arithmetic shard logs contain elapsed seconds and peak RSS
in KiB (one Lean thread). Compilation does not call Python.

To regenerate the four lists and mask in an empty scratch directory:

    python3 /path/to/wave5/Packet/generate_shift_samples.py --all-plans > candidates.txt
    python3 /path/to/generate_atlas13.py candidates.txt

Compare the five emitted Lean sources byte for byte. Only rows with
first axis 13 enter this shard. The larger candidate file is not a
trusted certificate and is not needed to replay the proof.
