# Replay

1. Verify the archive SHA256 in ARCHIVES.json. Each deterministic zstd
   tar contains a directory of Lean sources, scope and per-file hashes.
   Extract with tar --zstd -xf FILE.tar.zst and check SHA256SUMS.
2. Use Lean 4.33.1, the frozen mathlib and actual-geometry dependencies
   from the parent and preceding shared catalog proof. Configure
   LEAN_PATH and run Replay/replay_case.py CASE BUILD_DIR Replay/guard.sh.
   Only one heavy check runs at a time. Receivers with at least 2,000
   columns or a memory-bound bundled run use six separate modules.
   Do not import both variants of the same receiver.
3. Elaborate Draft/Dispatch only after its actual grid imports exist.
   Mixed cases have FromExceptional assemblies, not unconditional grid
   proofs. Keep verified and unverified outputs separate.
4. The generators use the pinned receipt scripts at
   1660eff1a996e3ec08a68beabc19a621409667b0 and the archived middle,
   bank and wrapper templates. Place them in PinnedCoverage and
   PinnedBank or pass their paths. H3_RECEIPT_TOOLS controls the
   corresponding dual clean emitter. The optional cache ID should
   fingerprint all exact external imports and toolchain versions.
