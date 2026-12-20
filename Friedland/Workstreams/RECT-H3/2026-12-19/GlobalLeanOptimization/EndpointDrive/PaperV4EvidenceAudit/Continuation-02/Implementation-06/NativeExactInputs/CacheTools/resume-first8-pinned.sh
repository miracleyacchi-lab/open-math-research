#!/usr/bin/env bash
# Run via the frozen project's lake env. Do not point this at an active writer.
set -euo pipefail
base=$(realpath "$1"); state=$(realpath "$2")
C="$base/h3-third-geometry-rehydrate"
G="$base/h3-g29-rehydrate"
B="$base/h3-band-rehydrate"
R="$base/h3-durable-restart"
D="$base/h3-next-physical/ThirdGap"
export LEAN_PATH="$C/obj:$R/obj:$G/obj:$B/obj:${LEAN_PATH:-}"
mkdir -p "$C/log" "$C/obj" "$base/h3-recovery-tools"
journal="$C/log/manifest-resume.tsv"
printf 'module\texit\treason\tlog\tsha256\n' >>"$journal"
has() {
 local p q
 p=${1//.//}
 IFS=: read -ra dirs <<< "$LEAN_PATH:$(lean --print-prefix)/lib/lean"
 for q in "${dirs[@]}"; do [ -n "$q" ] && [ -s "$q/$p.olean" ] && return 0; done
 return 1
}
while IFS= read -r m; do
 has "$m" || { printf '%s\t66\tmissing-pinned-external\t-\t-\n' "$m" >>"$journal"; exit 66; }
done <"$state/EXTERNAL.txt"
while IFS=$'\t' read -r m src sh object oh status; do
 [[ "$m" = module || "$m" = ThirdGridFirst8Actual ]] && continue
 [[ "$(sha256sum "$base/$src" | cut -d' ' -f1)" = "$sh" ]] ||
   { printf '%s\t65\tsource-hash-mismatch\t%s\t-\n' "$m" "$src" >>"$journal"; exit 65; }
 if [[ "$object" != - && -s "$base/$object" ]]; then
  [[ "$(sha256sum "$base/$object" | cut -d' ' -f1)" = "$oh" ]] ||
    { printf '%s\t65\tobject-hash-mismatch\t%s\t-\n' "$m" "$object" >>"$journal"; exit 65; }
  printf '%s\t0\treuse-frozen-cache\t-\t%s\n' "$m" "$oh" >>"$journal"
  continue
 fi
 dst="$C/obj/$m.olean"; stamp="$C/log/$m.resume.sha256"
 if [[ -s "$dst" && -s "$stamp" ]] && (cd "$base"; sha256sum -c "$stamp" >/dev/null 2>&1); then
  printf '%s\t0\treuse-atomic-previous-resume\t-\t%s\n' "$m" "$(cut -d' ' -f1 "$stamp")" >>"$journal"; continue
 fi
 log="$C/log/$m.manifest-restore.log"
 # Atomic publishing is important after a failed or interrupted build.
 stage=$(mktemp -d "$C/obj/.resume.XXXXXX")
 rc=0
 (
  flock 9
  awk '/^MemAvailable:/{exit $2<4450000?1:0}' /proc/meminfo || exit 18
  cd "$base"
  timeout 220 lean -j1 -M3350 -o "$stage/$m.olean" "$src"
 ) 9>"$base/h3-recovery-tools/lean.lock" >"$log" 2>&1 || rc=$?
 if [[ "$rc" != 0 ]]; then
  case "$rc" in
   18) reason=memory-guard;;
   124) reason=restore-timeout;;
   134|137) reason=compiler-abort;;
   *) reason=compiler-diagnostic;;
  esac
  printf '%s\t%s\t%s\t%s\t-\n' "$m" "$rc" "$reason" "$log" >>"$journal"
  awk '/^import/{print "requires: "$0}' "$base/$src" >&2
  printf '%s stopped: %s (%s)\n' "$m" "$reason" "$log" >&2
  rm -rf "$stage"
  exit "$rc"
 fi
 test -s "$stage/$m.olean"
 mv "$stage/$m.olean" "$dst"; rm -rf "$stage"
 (cd "$base"; sha256sum "$src" "${dst#"$base/"}") > "$stamp.tmp"
 mv "$stamp.tmp" "$stamp"
 printf '%s\t0\trestore-only\t%s\t%s\n' "$m" "$log" "$(sha256sum "$dst"|cut -d' ' -f1)" >>"$journal"
done < "$state/CLOSURE.tsv"
exec bash "$D/replay-first8.sh" "$base"
