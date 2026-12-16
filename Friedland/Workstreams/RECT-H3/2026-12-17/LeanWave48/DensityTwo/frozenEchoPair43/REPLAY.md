# Replaying the two-axis terminal

The accepted direct compiler receipts are included in this packet.
Use the documented restoration step in PROOF.md for all 267 exact
source files. The 47 named external imports come from Lean 4.33.1
and the pinned mathlib revision (see THEOREMS.json). Do not use
PacketBinMoments or PacketBinExtract from Wave6.

Check the directory against SHA256SUMS and the restored source root
against LOCAL_CLOSURE.sha256. The first item in each LOCAL_CLOSURE
line is SHA256; the second is a filename in topological order.
Process the modules one at a time with the ordinary resource guard.
The two finite inputs in ORDER used the 1450 MiB process cap; the
Mathlib terminal used 3600 MiB. Preserve any accepted object with
an exact same source identity instead of rebuilding blindly.
For a separate checker replay, process the imported modules first,
then invoke `leanchecker -v EchoForestUnit26J41`. A successful
compiler run is not presented as this additional checker run.
