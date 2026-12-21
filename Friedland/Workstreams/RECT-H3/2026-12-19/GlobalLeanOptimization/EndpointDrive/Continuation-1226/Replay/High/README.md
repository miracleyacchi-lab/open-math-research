# Isolated high-deficit relink (12:26)
Baseline research SHA: 0244604b74559661a5cd62201e63938354e3eab7.
No official exclusion can be inferred from intermediate receipts.
- The 34-row archived manifest was checked against all staged source hashes before running.
- Replay pins the six preverified 11:59 light objects and reuses the accepted AdmissibleCenter object unchanged; that object is byte-identical to the prior local output. PIN-SHA256 lists object hashes.
- The standalone Schubert incidence proof differs from the manifest candidate only by an extra axiom audit print. NormalIncidence uses accepted SharedSpineSchubertIncidenceLight1159 directly; INCIDENCE-ALIAS-SHA256 gives the exact one-import diff pins, separate from the baseline manifest.
- relink.sh uses exact active 11:04 D7 and high-closure base search order after the isolated local layer, normal shared flock, MemAvailable floor, strict Lean 4.33.1 -j1 -M3350 -DwarningAsError=true, and independent leanchecker -v. Success receipts hash source, object, and both logs.
- ACTUAL-SOURCE-DAG.log is a staged-source census, normalizing renamed modules (5,779 to 5,749). No old affected producer is imported by the staged source DAG. This is not a measured final RSS result.
- Run from workspace: bash h3-publish-1226/Replay/High/relink.sh "$PWD" "$PWD/h3-publish-1226/Pending/High" "$PWD/h3-publish-1226/Replay/High". Do not run a duplicate worker while the first is still active.
- On true memory failure stop and preserve its raw logs, first-failing module, and RSS; do not retry the same closure. A guard wait is not a Lean failure.
