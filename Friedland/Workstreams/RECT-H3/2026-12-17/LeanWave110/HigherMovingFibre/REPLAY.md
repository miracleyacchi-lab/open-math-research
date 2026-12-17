# Actual fixed-fibre moving-contact guard and conditional density

The narrow source and proof boundaries are in AUDIT.md. BUILD_ORDER
lists the two new Lean modules. DEPENDENCIES.tsv records SHA256 and
source-closure hashes against the precise Mathlib and previously
checked projective imports. Recheck using Lean 4.33.1:
    lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean
    leanchecker -v MODULE
VERIFY.tsv measures successful strict compilation
and cached-import replay, not a Left to Solve acceptance run.
The audited declarations depend only on propext, Classical.choice,
and Quot.sound.
