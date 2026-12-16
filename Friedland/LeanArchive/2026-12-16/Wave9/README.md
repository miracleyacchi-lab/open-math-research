# Lean Wave 9 preservation

This volume preserves the literal width-nine source bundle (75 checked
files and ten drafts, separated inside the archive), two independent
four-row numerical artefacts, and their verification status.
The factored GF(5) computations are external exact arithmetic, not Lean.
The ternary draft did not fit the Lean kernel memory cap and is not cited
as a proof. Later versions must not overwrite the earlier archive.

From this directory, concatenate each file's ordered part names from
PARTS.json and compare the full size and SHA256 before unpacking. For
example: `cat Parts/wave9-sources-all.tar.gz.part* > wave9-sources-all.tar.gz`.
Use the ordinary checked imports in LeanWave9, never the draft paths.
