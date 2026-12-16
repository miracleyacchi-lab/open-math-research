# Kernel replay of the whole project closure below the narrow field

Offline audit, **not imported by any proof**. Start in the same Lean 4.33.1
environment as the checked NarrowFinal28, with its compiled .olean files
and historical project dependencies on LEAN_PATH. Run:

    sha256sum -c SHA256SUMS
    lean -j1 -M3500 ReplayClosure28.lean

The driver follows the actual binary imports, records each project module,
and gathers its declarations. The external base consists only of standard
toolchain/library imports. It rejects project axiom declarations, a terminal
already present in the base, or a project module loaded into that base.
It calls the standard Lean.Environment.replay on the combined project map and
requires the full type and body of the restored terminal theorem to match.
It checks every safe, total declaration against the type in the replayed
kernel map. The incremental kernel environment is read directly; this avoids
the imported-only lookup of the elaborator-level map on a rewrapped kernel.
Like the stock leanchecker, Lean.Environment.replay omits unsafe/partial
implementation declarations and verifies the kernel-relevant declarations.
This is not an independent check of Mathlib, a separate proof assistant,
or an official Left to Solve result.

The 159 distinct project modules observed in the run coincide with the
61 live modules in the seven upper packets and the 98 historical project
imports listed in older.tsv. Historical object hashes are the resolved
.olean objects; resolved source files are indexed separately as a cross-check
and not asserted to have been independently rebuilt in this audit. Plateau
resolved via different earlier source and object directories; the object
alongside that source was independently hashed and found byte-identical to
the first resolved object (SHA256 c7fc6689e772842e4ae82a28c444d6e9169eb1481b9f6adf6c19b13353e293e6).

PROJECT_ORDER sorts project dependencies first, PROJECT_IMPORTS.tsv records
project dependencies from the captured source imports, and PROJECT_OBJECT_SHA256
and PROJECT_SOURCE_SHA256 bind the corresponding artifacts. The binary import
set is independently emitted by the driver and checked to equal this roster.
Optional identity audit: `python3 check_freeze.py --sources` with project
modules on LEAN_PATH. It checks the first resolved object and prefers a
source alongside that object, ignoring source-only stale drafts earlier on
the path (PacketBinExtract, PacketBinMoments). If absent, it falls back to
the first resolved source. New builds can have different object hashes;
the object list is intended to identify the exact archived verification.
