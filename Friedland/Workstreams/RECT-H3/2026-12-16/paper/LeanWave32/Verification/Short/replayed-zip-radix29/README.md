# Independent project-kernel audit: RectangularH3.OrbitFixed28.Five.Radix29.has_block and RectangularH3.OrbitFixed28.Five.Packed.good_zip

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Use the indicated compiled project objects on LEAN_PATH and run:

    lean -M3500 -j1 -DwarningAsError=true ReplayShortBoth29.lean

The driver follows the actual imported project modules, rejects project axioms, builds an external library base, and independently replays the declarations with Environment.replay. It checks equality of both original and replayed terminal types and proof bodies. Safe declarations are counted in the output; unsafe or partial auxiliary declarations are excluded from the comparison by design. The driver is post-build only, not imported into proofs. It is adapted from ReplayClosure28 (Upper34). Source and local object hashes in PROJECT_SHA256 identify exactly what was read; flatten file names when checking across directories. Objects built on different machines need not be byte-identical.

Scope: both named theorems and their joint project closure, not the external libraries, other concrete certificates or global H3. This is not an official checker result.
