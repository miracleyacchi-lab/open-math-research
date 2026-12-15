# Replay

- node verify_short_63.mjs replays the complete finite residue-start test at 63≤a<1018 and checks all exceptional plateau starts against the listed archived gates. Its log is short-63.log.
- node verify_short_packets.mjs enumerates all first widths at 14≤a≤62, reconstructs and independently validates the clean actual \(q=1\) packets, and checks exact equality of the fifteen leftover bases with the supplement lists. Its log is short-packets-all.log.
- node verify_small_y.mjs checks actual named-label and exterior inequalities in all thirteen normalized \(m=1\) cluster cases. node verify_two_excess.mjs checks the final two actual fixed-residue excess proofs. See corresponding logs. These finite calculations check arithmetic and packet conditions, not the full tangent determinants.
- sha256sum -c SHA256SUMS verifies committed files. The growing-Q theorem is mathematical and has no finite computation dependency.
