# H3 2039 selective dependency custody

This script set is for restoring explicitly needed imports; never silently substitute a different hash or materialize all 8215 routes. All paths relative to the selected workspace. Set H3_RESTORE_WORKSPACE to the workspace root if this file is moved.

Expected layout: h3-dot-base-recovery/base contains validated runtime v and exact extracted prev, scope, arch, fc, now. library-inputs and parent-inputs contain archives identified by exact SHA in base-files.tsv and base-dependencies.sha256. h3-dot-parent-restores contains verified parent archives (see relative JSON). h3-dot-integration-candidates contains the initial serialized header scanner and manifest.

Start with the requested missing module names: python3 materialize.py NameA NameB. For an existing manifest use no arguments. Enter base/v, source env65.sh, then python3 incremental_scan.py; reads serialized headers only and never imports target proofs. Repeat until no unknown project modules, noting any unresolved registry locations.

The downloaded archive paths and manifest contents are expected to match the user's saved 1114/2039 inputs. No full archive decompression is needed for common/pooled routes: stream only exact selected members to their canonical paths, SHA check and symlink. Sidecars always verified when known. Separate project-specific LEAN_PATH must preserve oldpath order; exact kernel verification is a separate step.

Envelope additions: exact historical env routes from H3_U1_Handoff and H3_Range117_Lean checked by registry SHA, selective U1 old-compiled stream, checked Grid65 and RuntimePatch65 manifests. Use `seal_selection.py` to verify the byte identity of each observed header-graph file against its saved package manifest and record relative paths, archive member and imports. The restore scripts never claim proof verification.

Priority seed mode: `incremental_scan.py --focus Equations FlatSweep Repeat`; leaves the non-selected frontier intact. `focus_frontier.py MANIFEST SEED...` prints known closure frontier names. FA helper exact selected object manifest is independently hash-checked and stored in FA-helper-selected-closure.json (header dependency completeness only).
