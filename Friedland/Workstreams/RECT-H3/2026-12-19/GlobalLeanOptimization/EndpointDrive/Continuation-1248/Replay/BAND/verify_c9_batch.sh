#!/usr/bin/env bash
set -eu
B=$(pwd)
P="$B/h3-band-1248"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$B/h3-restored-v4"
lake env bash -c '
  B="$1"; P="$2"; cd "$P"
  export LEAN_PATH="/tmp/h3-d8-1104/obj:$B/h3-fivecore-poles/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$B/h3-band-window0/obj:/tmp/h3-band-actual-ultra4:$LEAN_PATH"
  function verify {
    local m="$1"
    python "$P/time_receipt.py" timeout 20 lean -j1 -M3350 -DwarningAsError=true -o "/tmp/h3-d8-1104/obj/$m.olean" "$m.lean" >"$m.strict.log" 2>&1
    local s=$?; echo strict-exit=$s >>"$m.strict.log"
    [ "$s" = 0 ] || return "$s"
    python "$P/time_receipt.py" timeout 20 leanchecker -v "$m" >"$m.kernel.log" 2>&1
    s=$?; echo kernel-exit=$s >>"$m.kernel.log"
    return "$s"
  }
  export -f verify
  export P
  (
    t0=$(date +%s.%N); flock -w 360 9 || exit 19
    awk "/^MemAvailable:/ {exit \$2<4450000?1:0}" /proc/meminfo || exit 18
    t1=$(date +%s.%N)
    timeout 60 bash -c "for m in BandPilotWin0C9Tile{1,2,3,4}1248 BandPilotWin0C9TapeJoined1248 BandPilotWin0A9FromTape1248; do verify \"\$m\" || exit \$?; done"
    s=$?
    t2=$(date +%s.%N)
    printf "queue=%s\nstart=%s\nend=%s\nexit=%s\n" "$t0" "$t1" "$t2" "$s" > c9-batch-guard.log
    exit "$s"
  ) 9>"$B/h3-recovery-tools/lean.lock"
' _ "$B" "$P"
