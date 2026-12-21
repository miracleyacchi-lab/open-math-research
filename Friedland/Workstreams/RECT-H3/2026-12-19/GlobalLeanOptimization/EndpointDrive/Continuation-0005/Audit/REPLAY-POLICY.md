# Verification and replay

Only modules listed with both phases completed in ACCEPTANCE.tsv are accepted.
Verified objects are used by SHA-256, not replayed. The current root's source,
object and both raw logs were checked against the previous accepted manifest.
Each lane's zip/tar or source/log directory is a checkpoint, not a new axiom or
proof of the end-to-end theorem.

Lean 4.33.1, lean -j1 -M3350 -DwarningAsError=true, strict 22 seconds;
leanchecker -v independent limit 17 seconds; shared flock; pre-start
MemAvailable >= 4450000 KiB; only propext, Classical.choice, Quot.sound.
Keep queue-only exit 75, compile errors, strict-only and two-phase checked
states distinct. Group holding time includes process overhead, not just CPU,
and overlapping wait events do not add up to the checkpoint's elapsed time.

For an archive split into `.partNN`, concatenate parts in byte order and
verify the complete compressed archive against ARCHIVE-SHA256SUMS before
unpacking. Do not replace earlier canonical sources or objects in place.
