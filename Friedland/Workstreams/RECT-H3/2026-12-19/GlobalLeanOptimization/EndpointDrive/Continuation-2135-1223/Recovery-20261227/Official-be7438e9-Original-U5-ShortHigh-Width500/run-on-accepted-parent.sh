#!/usr/bin/env bash
set -euo pipefail;cd "$(dirname "$0")"
ROOT=/workspace/scratch/2ad3bf610b58;base="$ROOT/restored-h3-1227";d="$ROOT/h3-recovery-1227/u5-port-join";u="$ROOT/u3-1227";m=ActualH3OriginalFirstSecondThirdBankFourthSixMarkAndFifthShort500Dec27;pr=ActualH3AfterU1U2U4AndTheGenuineAnyOwnerQuotaBankOnTheEntireThirdDec27
test "$(sha256sum "$u/cold-official-bank89/$pr.olean"|cut -c1-8)" = 74e3cbf4
test -f ACCEPTED-PARENT;test "$(cut -c1-64 ACCEPTED-PARENT)" = "$(sha256sum "$u/cold-official-bank89/$pr.olean"|cut -c1-64)"
P="$u/cold-official-bank89:$u/cold-any89:$u/cold-bank89:$u/cold-eleven89:$ROOT/u4-1227/actual-fourth-cold/objects:$ROOT/u2-restore-1227/cold-remote-verified-official-U1-and-U2/delta:$ROOT/u1-1227/cold-official200:$(cat "$ROOT/h3-recovery-1227/recovered-root-physical.path")"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH" LEAN_PATH="$PWD:$d/readback-any-high500/separate:$d/library-high500-readback/separate:$d/library-562-readback/separate:$P"
exec 8>>"$base/lean.lock";flock 8;while [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -lt 7500000 ];do sleep 2;done;test ! -f strict.time
r(){ local nm="$1";shift;python "$d/timestamp_run.py" "$nm.time" "$@" > "$nm.log" 2>&1; }
r strict lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"
r type lean -j1 -M6000 -DwarningAsError=true AuditOfficialFourthAndFifth500Dec27.lean
r K leanchecker -v "$m"
sha256sum "$m.lean" "$m.olean" > VERIFIED; cat VERIFIED *.time
