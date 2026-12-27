set -euo pipefail;cd "$(dirname "$0")";r=/workspace/scratch/2ad3bf610b58;w="$r/h3-recovery-1227/u5-port-join";b="$r/restored-h3-1227";m=U5OriginalLowArmExactlyAfterEntireWidth192FromOffsetThirteenDec27
export PATH="$b/toolchain/lean-4.33.1-linux/bin:$PATH" LEAN_PATH="$PWD:$w/low-receivers-and-unbounded-grid-custody/remote/separate:$w/readback-attributes/separate:$w/library-562-readback/separate:$(cat "$r/h3-recovery-1227/recovered-root-physical.path")"
exec 8>>"$b/lean.lock";flock 8;while [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -lt 7500000 ];do sleep 2;done;test ! -e strict.time
runit(){ local z="$1";shift;python "$w/timestamp_run.py" "$z.time" "$@" > "$z.log" 2>&1; }
runit strict lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean";runit audit lean -j1 -M6000 -DwarningAsError=true AuditTrueLowRemainderAtAllScopesDec27.lean;runit K leanchecker -v "$m";sha256sum "$m.olean" >verified
