#!/usr/bin/env bash
set -eu
B=$(pwd)
P="$B/$1"; m="$2"; suffix="$3"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$B/h3-restored-v4"
lake env bash -c '
  B="$1"; P="$2"; m="$3"; suffix="$4";
  cd "$P"; mkdir -p /tmp/h3-d8-1104/obj
  export LEAN_PATH="/tmp/h3-case3a-odd-0959/obj:/tmp/h3-case3a-two-0941/obj:$B/h3-third-legacy-exact/obj:/tmp/h3-case3a-divisible-0925/obj:/tmp/h3-d8-local-1159/obj:/tmp/h3-d8-1104/obj:$B/h3-fivecore-poles/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$B/h3-band-window0/obj:/tmp/h3-band-actual-ultra4":$B/h3-publish-1422/D8Factor/obj:"$LEAN_PATH"
  (
    flock -w 360 9 || exit 19
    awk "/^MemAvailable:/ {exit \$2<4450000?1:0}" /proc/meminfo || exit 18
    {  python "$P/time_receipt.py" timeout 50 lean -j1 -M3350 -DwarningAsError=true -o /tmp/h3-d8-1104/obj/"$m".olean "$m".lean; } >"strict$suffix.log" 2>&1
    s=$?; echo strict-exit=$s >>"strict$suffix.log"
    if [ "$s" = 0 ]; then
      {  python "$P/time_receipt.py" timeout 50 leanchecker -v "$m"; } >"kernel$suffix.log" 2>&1
      k=$?; echo kernel-exit=$k >>"kernel$suffix.log"
      exit "$k"
    fi
    exit "$s"
  ) 9>"$B/h3-recovery-tools/lean.lock"; status=$?
  cat "strict$suffix.log"; cat "kernel$suffix.log" 2>/dev/null
  exit "$status"
' _ "$B" "$P" "$m" "$suffix"
