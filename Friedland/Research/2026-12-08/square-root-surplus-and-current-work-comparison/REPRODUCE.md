# Reproduction

Use Python 3 with NumPy for the mixed finite-field controls. The geometric
inequality/label controls, arithmetic controls and bundle verifier use the
Python standard library. No network access is needed for these commands.

From the extracted bundle directory:

    python verify_bundle.py
    python geometry/check_sqrt_surplus.py
    python root/check_sqrt_tail.py
    python mixed/verify_universal_pair.py
    python verify_bundle.py

The current check scripts rewrite only their own deterministic JSON result
files. They do not edit proof sources or the frozen baseline. The first
verifier checks the saved state; the second verifies deterministic replay
against the saved manifest.

The baseline contains the full previous checked package, including its
own source records, literal original-equation tests, arithmetic tests,
proof components and reviews. To verify its frozen integrity alone:

    python baseline/verify_bundle.py

Do not rerun baseline/assemble_bundle.py: it is an unchanged historical
packaging program whose source-layout assumptions belong to the previous
working directory. The baseline verifier and its proof/input snapshots are
the relevant preserved artifact.

assemble_bundle.py rebuilds only the current integrated proof, indexes,
manifests and a ZIP in the parent directory. It does not edit component
proofs. The exact original source repositories/commits/paths are listed
in SOURCE_MANIFEST.json. Historical relative paths in unchanged texts
can be resolved through that manifest and the baseline's SOURCE_INDEX.md.

The general geometric and universal-pencil theorems require reading their
proofs. Finite checks and hash consistency do not replace proof, and none
of these commands invokes Lean.

