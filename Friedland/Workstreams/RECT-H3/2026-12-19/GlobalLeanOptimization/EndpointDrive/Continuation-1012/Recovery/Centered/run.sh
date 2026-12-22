#!/bin/bash
set -eu
R=$PWD; D=$R/h3-1012-centered; T=$R/h3-toolchain-0330
export H3_LEAN_SHARED_LOCK="$T/h3-lean.lock"
export LEAN_PATH="$D/Verified:$R/h3-lane1-0922/base-selected:$R/h3-0857-early:$R/h3-0922-early:$R/h3-0945-early:$R/h3-0857-early/legacy223-original/obj:$R/h3-0857-early/wing4-original/obj:$(cat "$R/h3-publish-0945/OfficialReplay/CorrectedUnion/StandardPath")"
export LEAN_KERNEL_PATH="$LEAN_PATH"
for m; do
  [[ ! -e "$D/Verified/$m.accepted" ]] || continue
  [[ ! -e "$D/STOP" ]] || break
  f="$D/Verified/$m.lean"; cp "$D/Source/$m.lean" "$f"
  python3 - "$f" "$D/Verified/$m.audit-decls" <<'PY'
import sys,re,pathlib
p=pathlib.Path(sys.argv[1]); stack=[]; audit=[]
for l in p.read_text().splitlines():
 m=re.fullmatch(r'namespace ([\w.]+)', l)
 if m:stack.append(m[1]);continue
 m=re.fullmatch(r'end ([\w.]+)',l)
 if m and stack and m[1]==stack[-1]:stack.pop()
 m=re.fullmatch(r'#print axioms ([\w.\']+)', l)
 if m:
  prefix='.'.join(stack)
  audit.append((prefix+'.' if prefix and not m[1].startswith(prefix+'.') else '')+m[1])
assert audit, p
pathlib.Path(sys.argv[2]).write_text('\n'.join(audit)+'\n')
PY
  bash "$R/h3-publish-0330/Operations/guarded_verify.sh" "$T/lean-4.33.1-linux/bin" "$m" "$D/Verified" || { tail -16 "$D/Verified/$m.strict.log"; exit 1; }
  echo "ACCEPTED $m"
done
