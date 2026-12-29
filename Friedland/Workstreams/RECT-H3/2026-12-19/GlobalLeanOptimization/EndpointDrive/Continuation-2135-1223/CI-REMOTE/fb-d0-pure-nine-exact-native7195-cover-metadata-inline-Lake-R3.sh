#!/usr/bin/env bash
# Exact D0 complete native7195 phase cover: 9 new pure source units; 12 previously K accepted raw parents are restore-only.
# Seven stored exact tags or actual Flex checker; no geometric proof or cut claim.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fb-d0-pure-nine-exact-native7195-cover'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-current-narrow-phase.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=Rotate_Ring lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -k "$W"
awk '/^MemAvailable:/{seen=1; if($2<7000000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<6000000)}'
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c - | tee runtime-check.log
timeout 120 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$W"
export LEAN_KERNEL_PATH="$W"
lean --version | tee lean.version
grep -F "version $LVER," lean.version
test "$(command -v lean)" = "$W/lean-$LVER-linux/bin/lean"
test "$(command -v leanchecker)" = "$W/lean-$LVER-linux/bin/leanchecker"
(
  cd "$W/lean-$LVER-linux/lib/lean"
  printf '%s  %s\n' 9ed3667be31b6ce04b831418a8bc9e99c44804b8ddaf52f6ebbdebfd26d8409e Init.olean c94f010d3e1d6d4e6dc45c23fd61b0ad1e6e16b9f3e122233831303fdf9e553b Init/Data/Nat/Div/Lemmas.olean | sha256sum -c -
) | tee standard-check.log
emit_verified_return() {
  local a="$1" n="$2" bytes sha p ps pn pc
  bytes=$(wc -c < "$a");sha=$(sha256sum "$a"|cut -d' ' -f1)
  if (( bytes<=1048576 ));then
    printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$n" "$bytes" "$sha"
    base64 -w 3000 "$a" | sed 's/^/H3_ARTIFACT_CHUNK /'
    printf '\nH3_ARTIFACT_END %s\n' "$sha"
  else
    # Numbered pieces (600,000 bytes or less), ordered and aggregate checked.
    split -b 600000 -d -a 3 "$a" "$a.part"
    local -a parts=("$a".part[0-9][0-9][0-9])
    pc=${#parts[@]}
    [[ "$pc" -ge 2 ]]
    [[ "$(cat "${parts[@]}" | sha256sum | cut -d' ' -f1)" == "$sha" ]]
    printf 'H3_ARTIFACT_AGGREGATE_BEGIN %s %s %s %s\n' "$n" "$bytes" "$sha" "$pc"
    for p in "${parts[@]}"; do
      ps=$(sha256sum "$p"|cut -d' ' -f1);pn=$(wc -c < "$p")
      (( pn<=600000 && pn>0 ))
      printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$(basename "$p")" "$pn" "$ps"
      base64 -w 3000 "$p" | sed 's/^/H3_ARTIFACT_CHUNK /'
      printf '\nH3_ARTIFACT_END %s\n' "$ps"
    done
    printf 'H3_ARTIFACT_AGGREGATE_END %s %s %s\n' "$n" "$sha" "$pc"
  fi
}

cat > source-transport.json <<'D0_DATA'
{
  "archive": "H3-FB-D0-Exact-Native7195-Seven-Tag-Forward-Flex-Pure-Cover-Nine-New-Modules-Twelve-Old-Parents-SOURCE-ONLY-Dec29.tar.xz",
  "bytes": 103208,
  "sha256": "703f2af486da58b0f35b1fbda3612a5ea18db1096f561a3bfc69ef7cabb85bb7",
  "text_name": "H3-FB-D0-Exact-Native7195-Seven-Tag-Forward-Flex-Pure-Cover-Nine-New-Modules-Twelve-Old-Parents-SOURCE-ONLY-Dec29.tar.xz.b64.txt",
  "text_bytes": 137613,
  "text_sha256": "8c4f8cdd2d78692caeb40dab5890a7ecae0d033bad222f0417d9400e0d1586a5",
  "text_blob": "4eee5ce9e9bafe530e8cda075a3c327b468b8984"
}
D0_DATA
python3 - <<'SOURCE_VERIFY' | tee source-capsule-member-check.log
from pathlib import Path as P
import hashlib,base64,io,tarfile,json,os,subprocess,re
H=lambda b:hashlib.sha256(b).hexdigest()
m=json.load(open('source-transport.json'));c=os.environ['CAPSULE_COMMIT'];assert re.fullmatch(r'[0-9a-f]{40}',c)
prefix='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+c+'/'+prefix+m['text_name'];p=P(m['text_name'])
subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
t=p.read_bytes();assert len(t)==m['text_bytes'] and H(t)==m['text_sha256']
b=base64.b64decode(t.strip(),validate=True);assert len(b)==m['bytes'] and H(b)==m['sha256'];P(m['archive']).write_bytes(b)
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as z:
 for f in z:
  assert f.isfile() and not P(f.name).is_absolute() and len(P(f.name).parts)==1 and '..' not in P(f.name).parts and not P(f.name).exists(),f.name
  P(f.name).write_bytes(z.extractfile(f).read())
subprocess.run(['sha256sum','-c','SHA256SUMS'],check=True)
q=json.load(open('exact-two-root-old-pure-parent-closure.json'));assert len(q['modules'])==len(q['archive_pins'])==12
assert len(json.load(open('nine-module-exact-new-stage-plan.json')))==9
v=P('exact-2187-standard-proof-facets-pins.tsv').read_bytes();assert H(v)=='f820d52f80cf4b38ad885982b48e2af6593d1a94bafe69673350bb8368fae3bd'
print('EXACT_SOURCE_PACK_9_NEW_12_PRIOR_LOAD_ONLY',m['sha256'])
SOURCE_VERIFY
mkdir donors
python3 - <<'FETCH'|tee all-native-flex-original-parent-raw-check.log
import urllib.request,hashlib,tarfile,io,base64,json,pathlib,re,time
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('exact-flex-core-parent-and-donor-pins.json')):
 assert re.fullmatch(r'[0-9a-f]{40}',p['commit']) and isinstance(p['members'],int)
 root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
 def get(f):
  for attempt in range(4):
   try:
    with urllib.request.urlopen(urllib.request.Request(root+f,headers={'User-Agent':'H3 exact accepted originals and selected Flex definition raw'}),timeout=80) as r:
     assert r.status==200;q=r.read(2400000);assert len(q)<2400000
    return base64.b64decode(b''.join(q.split()),validate=True)
   except (OSError,AssertionError):
    if attempt==3:raise
    time.sleep(2**attempt)
 if p.get('donor'):
  pieces=[]
  for part in p['parts']:
   raw=get(part['file']);assert len(raw)==part['bytes'] and H(raw)==part['sha'];pieces.append(raw)
  b=b''.join(pieces);assert len(b)==591852
 else:b=get(p['file'])
 assert H(b)==p['sha']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
  rows=[x.split('  ',1)for x in t.extractfile(p['sums']).read().decode().splitlines()]
  assert len(rows)==p['members'] and set(n for h,n in rows)==set(t.getnames())-{p['sums']} and all(H(t.extractfile(n).read())==h for h,n in rows)
  if 'accept' in p:assert p['marker'] in t.extractfile(p['accept']).read().decode()
  for n,h in p.get('source',{}).items():assert H(t.extractfile(n).read())==h
  if p.get('donor'):assert len(t.extractfile('Flex40.lean').read())==24877 and H(t.extractfile('Flex40.lean').read())==p['source_sha']
  for n,h in p['raw'].items():
   raw=t.extractfile(n).read();assert H(raw)==h
   if p.get('donor'):
    assert n=='Flex40.olean' and len(raw)==2250728
    pathlib.Path('donors/'+n).write_bytes(raw)
   else:pathlib.Path(n).write_bytes(raw)
   print('ACTUAL_EXACT_PRIOR_ORIGINAL_RAW',n,len(raw),H(raw),len(rows),flush=True)
FETCH
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain|sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Tactic.Ring
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && env -u LEAN_PATH -u LEAN_KERNEL_PATH lake env printenv LEAN_PATH);test -n "$LP"
export LP W LVER
python3 - <<'VALIDATE_PURE9_LAKE_PATH' | tee pure9-actual-Lake-standard-path-components.log
from pathlib import Path as P
import os
w=P(os.environ['W']).resolve();m=(w/'mathlib').resolve();rt=(w/('lean-'+os.environ['LVER']+'-linux')).resolve()
opt=(m/'.lake/packages/Cli/.lake/build/lib/lean').resolve()
parts=os.environ['LP'].split(':');assert parts and all(parts),'empty clean Lake path'
for i,x in enumerate(parts):
 q=P(x);assert q.is_absolute(),('nonabsolute',i,x)
 q=q.resolve();assert q.is_relative_to(m) or q.is_relative_to(rt),('outside pinned carrier',i,q)
 print('ACTUAL_PURE9_LAKE_COMPONENT',i,str(q),'exists_dir='+str(q.is_dir()))
 if not q.is_dir():
  assert q==opt and not q.exists(),('unexpected missing or non-directory',i,q)
  print('KNOWN_OPTIONAL_CLI_PENDING_REQUIRED_HASH',q)
VALIDATE_PURE9_LAKE_PATH
export H3_PINNED_FLEX_LITE_LEAN_PATH="$W:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH"
python3 - <<'FCT'|tee mathlib-raw-facet-check.log
import hashlib,pathlib,os
rows=pathlib.Path('exact-2187-standard-proof-facets-pins.tsv').read_text().splitlines();assert len(rows)==2187 and len({x.split('\t')[2]for x in rows})==2187
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')];total=0
for row in rows:
 h,size,n=row.split('\t');p=next((q/n for q in paths if (q/n).is_file()),None)
 assert p and p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
 total+=int(size)
assert total==484165952
print('actual exact 2187 proof facets',total)
FCT
python3 - <<'PURE9_EXACT_CLI_OMISSION' | tee pure9-exact-optional-path-omission.log
from pathlib import Path as P
import os,hashlib
w=P(os.environ['W']).resolve();m=(w/'mathlib').resolve();rt=(w/('lean-'+os.environ['LVER']+'-linux')).resolve();rtlib=rt/'lib/lean'
opt=(m/'.lake/packages/Cli/.lake/build/lib/lean').resolve()
f=P('exact-2187-standard-proof-facets-pins.tsv');assert hashlib.file_digest(f.open('rb'),'sha256').hexdigest()=='f820d52f80cf4b38ad885982b48e2af6593d1a94bafe69673350bb8368fae3bd'
d={}
for row in f.read_text().splitlines():
 h,z,n=row.split('\t');assert n not in d and n.split('/')[0]!='Cli' and not n.split('/')[0].startswith('Cli.olean'),n
 d[n]=(h,int(z))
assert len(d)==2187 and sum(z for _,z in d.values())==484165952
paths=[];missing=0
for x in os.environ['LP'].split(':'):
 assert x and P(x).is_absolute(),x
 q=P(x).resolve();assert q.is_relative_to(m) or q.is_relative_to(rt),q
 if not q.is_dir():
  assert q==opt and not q.exists(),q
  missing+=1
 else:
  if q not in paths:paths.append(q)
assert paths and rtlib.is_dir()
if rtlib not in paths:paths.append(rtlib)
print('ACTUAL_PURE9_2187_HASH_VERIFIED_NO_CLI_REQUIRED',len(d),'optional_Cli_omitted',missing)
P('pure9-standard-verified-path.txt').write_text(':'.join(map(str,paths))+'\n')
PURE9_EXACT_CLI_OMISSION
export H3_PINNED_FLEX_LITE_LEAN_PATH="$W:$(cat pure9-standard-verified-path.txt)"
export LEAN_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH"
cat > audit-standard-named.py <<'AUDIT_STD'
import re,sys,json,pathlib
f=pathlib.Path(sys.argv[1]);s=f.read_text();expected=set(sys.argv[2:])
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
assert len(rows)==len(expected) and set(n for n,_ in rows)==expected,rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows)
assert 'sorryAx' not in s and 'error:' not in s
f.with_suffix('.json').write_text(json.dumps(dict(verified_named_std3=rows),indent=2)+'\n')
AUDIT_STD

run_stage () {
 local T="$1" A="$2";shift 2
 local AUD="Audit$T.lean"
 awk '/^MemAvailable:/{seen=1;if($2<7000000)bad=1}END{exit(!seen||bad)}' /proc/meminfo || return 1
 if ! /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$T.strict.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$T.olean" "$T.lean" > "$T.strict.log" 2>&1;then tail -60 "$T.strict.log";echo "NEW_STAGE_STRICT_FAILED $T";return 1;fi
 if ! /usr/bin/time -f 'exact_types_s=%e peak_rss_kib=%M exit=%x' -o "$T.type.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$AUD" > "$T.type-axioms.log" 2>&1;then tail -60 "$T.type-axioms.log";echo "NEW_STAGE_TYPE_FAILED $T";return 1;fi
 if ! python3 audit-standard-named.py "$T.type-axioms.log" "$@";then cat "$T.type-axioms.log";return 1;fi
 if ! /usr/bin/time -f 'independent_K_s=%e peak_rss_kib=%M exit=%x' -o "$T.kernel.metrics" timeout 120 leanchecker -v "$T" > "$T.kernel.log" 2>&1;then tail -60 "$T.kernel.log";echo "NEW_STAGE_K_FAILED $T";return 1;fi
 grep -Fx "replaying $T" "$T.kernel.log" || return 1
 if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' "$T.strict.log" "$T.type-axioms.log" "$T.kernel.log";then return 1;fi
 cat "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics"
 printf 'FBFC_CURRENT_EXACT_PHASE_AND_AFFINE_DEPENDENCIES_ACCEPTED; module=%s; exact_named_types=%s; std3; independent_K; no_cut\n' "$T" "$#"|tee "$T.acceptance.log"
 local -a files=("$T.lean" "$T.olean" "$AUD" "$T.strict.log" "$T.type-axioms.log" "$T.type-axioms.json" "$T.kernel.log" "$T.strict.metrics" "$T.type.metrics" "$T.kernel.metrics" "$T.acceptance.log" fixed-pins.log lean.version runtime-check.log standard-check.log exact-flex-core-parent-and-donor-pins.json all-native-flex-original-parent-raw-check.log mathlib-raw-facet-check.log exact-two-root-old-pure-parent-closure.json source-transport.json source-capsule-member-check.log)
 sha256sum "${files[@]}" > "$T.SHA256SUMS" || return 1
 sha256sum -c "$T.SHA256SUMS" || return 1
 tar -cJf "$A" -- "${files[@]}" "$T.SHA256SUMS" || return 1
 emit_verified_return "$A" "$A" || return 1
 touch "$T.actual-K-accepted"
 printf 'ACTUAL_NEW_STAGE_ACCEPTED %s %s\n' "$T" "$(sha256sum "$T.olean"|awk '{print $1}')"
}
# No registered tag is a Grid proof here. Confirm prior exact raw,
# then execute only the nine previously unaccepted pure cover modules.
python3 - <<'PARENT_AUDIT'
from pathlib import Path as P
import json,hashlib
m=json.load(open('exact-two-root-old-pure-parent-closure.json'))
for n,v in m['modules'].items():
 p=P(n+'.olean');assert p.is_file() and len(p.read_bytes())==v['bytes'] and hashlib.sha256(p.read_bytes()).hexdigest()==v['sha256'],n
print('EXACT_12_RESTORE_ONLY_OLD_PARENT_SHA256_PASS')
PARENT_AUDIT
accepted=0
while IFS= read -r T; do
 if ! python3 - "$T" <<'DEPEND'
import sys,json,hashlib,pathlib
T=sys.argv[1];m=json.load(open('exact-two-root-old-pure-parent-closure.json'));q=next(v for v in json.load(open('nine-module-exact-new-stage-plan.json')) if v['module']==T)
for dep in q['requires_prior_K']:
 if dep in m['modules']:
  assert hashlib.sha256(pathlib.Path(dep+'.olean').read_bytes()).hexdigest()==m['modules'][dep]['sha256']
 else:
  assert pathlib.Path(dep+'.actual-K-accepted').is_file(),dep
DEPEND
 then echo SKIP_DEPENDENT_NO_ACTUAL_K "$T";continue;fi
 mapfile -t targets < <(python3 - "$T" <<'TARGET_NAMES'
import json,sys
q=next(v for v in json.load(open('nine-module-exact-new-stage-plan.json')) if v['module']==sys.argv[1])
print('\n'.join(q['named_axiom_outputs']))
TARGET_NAMES
 )
 if run_stage "$T" "H3-FB-D0-Pure-Cover-$T-Strict-Type-Independent-K-Dec29.tar.xz" "${targets[@]}";then accepted=$((accepted+1));else echo D0_PURE_NEW_STAGE_NOT_ACCEPTED "$T";fi
done < <(python3 -c 'import json; print("\n".join(x["module"] for x in json.load(open("nine-module-exact-new-stage-plan.json"))))')
printf 'D0_PURE_EXACT_NATIVE7195_NINE_NEW_ACTUAL_K %s 9; geometry_and_all_7_actual_tags_still_required
' "$accepted"
test "$accepted" = 9
