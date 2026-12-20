#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
s=$root/h3-g29-rehydrate
tools=$root/h3-recovery-tools
export PATH="$tools/lean-4.33.1-linux/bin:$PATH"
exec 6>"$s/restore-first64-worker.lock"
flock -n 6 || { echo "Exact restore already queued"; exit 0; }
exec 7>"$s/physical-continuation.lock"
flock 7
cd "$root/h3-restored-v4"
export LEAN_PATH="$s/obj:$(lake env printenv LEAN_PATH)"
m=G29Small01Words0Receipt0
pinned="$root/h3-restored-v4/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/ActualFrontAndCoverage/G29"
sha=b37ac1440fcaa479509fd1ae765275c2f76155d90beb6ce3ec0a959127587813
cmp "$s/src/$m.lean" "$pinned/$m.lean"
[[ "$(sha256sum "$s/src/$m.lean" | cut -d' ' -f1)" == "$sha" ]]
grep -Eq 'exit=0' "$pinned/$m.strict"
grep -Eq 'exit=0' "$pinned/$m.kernel"
target="$root/h3-recovery-publish/G29/NativeImportRecovery"
mkdir -p "$target/original" "$target/rebuilt" "$root/h3-recovery-publish/G29/NewConsumers"
for ext in lean log strict kernel.log kernel; do cp -n "$pinned/$m.$ext" "$target/original/"; done
(
  cd "$target/original"
  sha256sum "$m".{lean,log,strict,kernel.log,kernel} > SHA256SUMS
  sha256sum -c --status SHA256SUMS
)
guard() {
  while true; do
    exec 9>"$tools/lean.lock"
    if flock -w 360 9 && awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo; then return; fi
    exec 9>&-; sleep 12
  done
}
unguard() { flock -u 9; exec 9>&-; }
[[ -s "$s/obj/G29Small01Words0Exec.olean" ]]
if [[ ! -s "$s/obj/$m.olean" ]]; then
  guard
  # Only regenerate the object from the accepted bytes. Original strict and
  # independent proof receipts are untouched; there is no new kernel replay.
  rc=0
  python "$s/run_timed.py" "$target/rebuilt/$m.restore" \
    timeout 130 lean -j1 -M3350 -DwarningAsError=true -R "$s/src" \
    -o "$target/rebuilt/$m.olean" "$s/src/$m.lean" \
    > "$target/rebuilt/$m.restore.log" 2>&1 || rc=$?
  if [[ "$rc" != 0 ]] || grep -Eq 'sorryAx|Lean.ofReduceBool' "$target/rebuilt/$m.restore.log"; then
    rm -f "$target/rebuilt/$m.olean"
    cat "$target/rebuilt/$m.restore.log"
    echo "native object restoration failed; original certification remains intact"
    exit 1
  fi
  cp "$target/rebuilt/$m.olean" "$s/obj/$m.olean"
  (
    cd "$target/rebuilt"
    printf '%s restore-only\n' "$sha" > "$m.source"
    sha256sum "$m".{restore,restore.log,olean,source} > SHA256SUMS
    sha256sum -c --status SHA256SUMS
  )
  unguard
  echo "$m restored from exact $sha; no repeat independent verification"
else
  echo "native $m already present"
fi
for m in G29Small01Words0All G29Temporal01LActual8Joined; do
  sha=$(sha256sum "$s/src/$m.lean" | cut -d' ' -f1)
  if [[ -s "$s/obj/$m.olean" && "$(cat "$s/log/$m.accepted" 2>/dev/null || true)" == "$sha strict-independent" ]]; then continue; fi
  guard
  python "$s/run_timed.py" "$s/log/$m.strict" timeout 130 lean -j1 -M3350 -DwarningAsError=true \
    -R "$s/src" -o "$s/obj/$m.olean" "$s/src/$m.lean" > "$s/log/$m.log" 2>&1 || { cat "$s/log/$m.log"; exit 1; }
  ! grep -Eq 'sorryAx|Lean.ofReduceBool' "$s/log/$m.log"
  python "$s/run_timed.py" "$s/log/$m.kernel" timeout 130 leanchecker -v "$m" > "$s/log/$m.kernel.log" 2>&1
  printf '%s strict-independent\n' "$sha" > "$s/log/$m.accepted"
  unguard
  out="$root/h3-recovery-publish/G29/NewConsumers/$m"
  mkdir -p "$out"
  cp -n "$s/src/$m.lean" "$s/log/$m".{accepted,strict,kernel,log,kernel.log} "$s/obj/$m.olean" "$out/"
  (cd "$out"; sha256sum "$m".{lean,accepted,strict,kernel,log,kernel.log,olean} > SHA256SUMS; sha256sum -c --status SHA256SUMS)
  echo "$m strict-independent $sha"
done
