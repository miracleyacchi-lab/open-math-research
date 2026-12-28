#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
base='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
test "$CAPSULE_PATH" = "${base}u2-actual-native-r6-cold-llr-pzero-high4-pinned-shared-return-r2-dec29.sh"
test "$(sha256sum "$(readlink -f "$0")"|cut -d' ' -f1)" = "$CAPSULE_SHA"
name=H3-Shared-Actual-R6-Cold-Current-Literal-LLR-Only-Actual-U2-PA102-Original-High4-Checked47-Metadata-Draft-Dec29.tar.xz
bundle=$(mktemp -d "$RUNNER_TEMP/h3-r6-native-p0-llr-bundle.XXXXXXXX")
mkdir "$bundle/source"
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$CAPSULE_COMMIT/$base$name" -o "$bundle/$name"
test "$(wc -c < "$bundle/$name")" -eq 40348
printf '%s  %s\n' 20427eda79250a7575b43342a97e5467e4b784b4e7e0bffb525635e3eeacb847 "$bundle/$name" | sha256sum -c -
python3 - "$bundle/$name" "$bundle/source" <<'PY'
import tarfile,pathlib,sys,hashlib
p,d=map(pathlib.Path,sys.argv[1:]);h=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(p,'r:xz') as t:
 names={};
 for m in t:
  assert m.isfile() and pathlib.Path(m.name).name==m.name and m.name not in names and m.size<1000000
  names[m.name]=t.extractfile(m).read()
 assert len(names)==16 and h(names['SHA256SUMS'])=='c6de4228643d4122ce9738452d0945415c5b9aac65e812344fefd92e4a2957ac'
 for l in names['SHA256SUMS'].decode().splitlines():
  sha,n=l.split('  ',1);assert h(names[n])==sha
  (d/n).write_bytes(names[n])
 (d/'SHA256SUMS').write_bytes(names['SHA256SUMS'])
PY
export H3_REVIEWED_DRAFT_DIR="$bundle/source"
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/h3-native-r6-p0-high4-actual-output"
staging="$RUNNER_TEMP/h3-native-r6-p0-high4-custody-ready"
mkdir "$staging"
# A failed math step is not hidden. Independently accepted selected-only
# custody remains returnable if a later official root step fails.
set +e
bash "$H3_REVIEWED_DRAFT_DIR/run-shared-native-r6-cold-p0-high4-checked47-only-dec29.sh"
rc=$?
set -e
if [[ -f "$H3_ACTUAL_OUTPUT_DIR/ACTUAL-P0-HIGH4-EXACT-NATIVE-RECEIPT.json" || -f "$H3_ACTUAL_OUTPUT_DIR/ACTUAL-SELECTED-ONLY-P0-HIGH4-RECEIPT.json" ]];then
 python3 - "$H3_ACTUAL_OUTPUT_DIR" "$staging" <<'RETURN'
import hashlib,json,pathlib,tarfile,sys,base64
p,d=map(pathlib.Path,sys.argv[1:]);h=lambda f:hashlib.file_digest(f.open('rb'),'sha256').hexdigest();manifest=p/'SHA256SUMS';rows=[l.split('  ',1)for l in manifest.read_text().splitlines()];assert rows and len({n for _,n in rows})==len(rows)
for sha,n in rows:assert pathlib.Path(n).name==n and (p/n).is_file() and h(p/n)==sha
names={n for _,n in rows};complete='ACTUAL-P0-HIGH4-EXACT-NATIVE-RECEIPT.json' in names
r=json.loads((p/('ACTUAL-P0-HIGH4-EXACT-NATIVE-RECEIPT.json' if complete else 'ACTUAL-SELECTED-ONLY-P0-HIGH4-RECEIPT.json')).read_text())
if complete:
 assert r['actual_changed_path']=='LLR' and r['other_five_literal_exact'] and r['actual_fresh_current_parent_and_selected_and_final_independent_K_exit0'] and r['standard_three_axioms_only'] and not r['whole_U2_closed'] and h(p/(r['final_module']+'.olean'))==r['final_raw_sha256']
else:
 assert r['selected_fresh_independent_K'] and r['actual_original_donor_full_body_type_levels_equal'] and r['std3_only'] and not r['new_official_root_accepted'] and h(p/(r['actual_module']+'.olean'))==r['actual_raw_sha256']
archive=d/('H3-U2-Actual-Native-R6-LLR-Pzero-High4-Exact-Graft-Dec29.tar.xz' if complete else 'H3-U2-Actual-Selected-Pzero-High4-R6-Only-Dec29.tar.xz')
with tarfile.open(archive,'x:xz',preset=4) as t:
 for n in sorted(names|{'SHA256SUMS'}):t.add(p/n,arcname=n)
assert archive.stat().st_size<=128*1024*1024
q={'actual_ready':True,'stage':'final-native-LLR-root' if complete else 'actual-selected-only','archive':archive.name,'bytes':archive.stat().st_size,'sha256':h(archive),'member_count':len(rows),'actual_receipt':r,'new_official_adoption_pending_remote_custody':True};(d/'RETURN-READY.json').write_text(json.dumps(q,indent=2)+'\n');print('H3_ACTUAL_RETURN_READY',json.dumps(q),flush=True)
# Actual bounded fallback identical to the successful v102 raw part protocol.
# If above 8MiB, preserve exact file/index for root's dedicated publisher;
# do not print arbitrary huge proof or save credentials.
if archive.stat().st_size<=8*1024*1024:
 b=archive.read_bytes();full=h(archive);print('H3_ACTUAL_ACCEPTED_ARCHIVE_BYTES',archive.name,len(b),'SHA256',full,flush=True)
 limit=327680 if len(b)>1048576 else len(b)
 for i,o in enumerate(range(0,len(b),limit)):
  v=b[o:o+limit];sha=hashlib.sha256(v).hexdigest();name=archive.name if len(b)<=1048576 else archive.name+'.part%03d'%i
  print('H3_ARTIFACT_BEGIN',name,len(v),sha,flush=True);enc=base64.b64encode(v).decode()
  for j in range(0,len(enc),3000):print('H3_ARTIFACT_CHUNK '+enc[j:j+3000])
  print('H3_ARTIFACT_END',sha,flush=True)
else:
 print('H3_ACTUAL_RETURN_OVER_STDOUT_LIMIT_DEDICATED_PUBLISHER_REQUIRED',archive.name,archive.stat().st_size,h(archive),flush=True)

RETURN
fi
printf 'H3_ACTUAL_OUTPUT_SOURCE_DIRECTORY %s\nH3_REVIEWED_CUSTODY_RETURN_DIRECTORY %s\n' "$H3_ACTUAL_OUTPUT_DIR" "$staging"
exit "$rc"
