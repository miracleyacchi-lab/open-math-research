After verifying the referenced input packet manifests and compiling the proof modules on the pinned Mathlib path, run:

    lean -j1 -M3350 -DwarningAsError=true ReplayCold51.lean

The checker traverses the imported project closure, imports only external libraries into the replay base, rejects project axioms and unchecked proof dependencies, and compares all listed terminal proof bodies and types after replay. The checker itself is not imported by the proofs.
