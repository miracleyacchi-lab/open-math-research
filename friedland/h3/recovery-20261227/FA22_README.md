# FA22 recovery

Run sh restore40C.sh in this directory for Cache40C. Verify FA22 with sha256sum -c FA22.sha256 and extract both FA22 archives in a fresh directory. Run sha256sum -c SHA256SUMS there.

FlatSweep and the 267 files come from H3_Rectangular_Lean_20261226.zip, H3Work/finish. handnew/burst comes from the identical embedded FACombo.zip. FA22_P50 provides three research objects from H3-P50-Base-20261223.zip plus archived source candidates from H3-Dot-3361-20261223.zip. No matching GaleUniformPeriod2258.lean recovered. Keep sources separate.

Prepend finish, handnew/burst, research in this order to the existing P50 research, rebuilt and Mathlib paths. Import Test267 succeeded with those paths. Both FACombo.Binary.sweepPart and FACombo.Test267.grid reported only propext, Classical.choice, Quot.sound. The grid theorem requires a sweep equality. RunTest267.log reports true from evaluation only. This is not a proof of that premise. Actual267 and Latest267 require the separate original chain and parent overlays.
