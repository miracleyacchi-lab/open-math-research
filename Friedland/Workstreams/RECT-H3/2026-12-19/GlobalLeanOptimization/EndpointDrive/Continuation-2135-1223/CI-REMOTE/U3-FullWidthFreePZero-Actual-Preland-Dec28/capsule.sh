#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
script_file=$(readlink -f "$0"); script_sha=$(sha256sum "$script_file"|cut -d' ' -f1)
[[ "$script_sha" == "$CAPSULE_SHA" ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-u3-full-free-pzero.XXXXXXXX")
mkdir -p "$W/cap/base/raw" "$W/results"
INDEX_COMMIT=bc875d959442b4253346919639c421f9c6d119ad
INDEX_PATH=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/U3-FullWidthFreePZero-Actual-Preland-Dec28/exact-free-preland-on-u2-r4-donor-and-standard-index.json
INDEX_SHA=283819dc108f111cae0d82c093d58aaa01be6ceb60267b9b8793ae6dc02918da
cd "$W"
df -Pk "$W"; grep -E '^Mem(Total|Available):' /proc/meminfo
awk '/^MemAvailable:/{ok=($2>=7532768)} END{exit !ok}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit($4<9500000)}'
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 90 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$INDEX_COMMIT/$INDEX_PATH" -o pinned-index.json
printf '%s  pinned-index.json\n' "$INDEX_SHA" | sha256sum -c -
python3 - "$W" <<'FETCH'
import hashlib,json,pathlib,base64,subprocess,tarfile,re,sys,io
w=pathlib.Path(sys.argv[1]); cap=w/'cap'; index=json.loads((w/'pinned-index.json').read_text())
H=lambda b:hashlib.sha256(b).hexdigest()
def get(commit,path):
 assert re.fullmatch(r'[0-9a-f]{40}',commit) and not path.startswith('/') and '..' not in pathlib.PurePosixPath(path).parts
 assert re.fullmatch(r'[A-Za-z0-9_./-]+',path),path
 return subprocess.check_output(['curl','--proto','=https','--tlsv1.2','-fsSL','--retry','2','--max-time','180',f'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/{commit}/{path}'])
def unpack(b):
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as t:
  out={}
  for m in t.getmembers():
   z=pathlib.PurePosixPath(m.name);assert m.isfile() and not z.is_absolute() and '..' not in z.parts and m.name not in out,m.name
   out[m.name]=t.extractfile(m).read()
  sums={n:h for h,n in (row.split('  ',1) for row in out['SHA256SUMS'].decode().splitlines())}
  assert set(sums)==set(out)-{'SHA256SUMS'},(set(out)-set(sums),set(sums)-set(out))
  for n,h in sums.items():assert H(out[n])==h,n
  return out
p=index['pack'];bb=b''
for i,part in enumerate(p['parts']):
 assert i==part['i'];b=base64.b64decode(b''.join(get(part['commit'],part['path']).split()),validate=True)
 assert len(b)==part['n'] and H(b)==part['sha256'],i;bb+=b
assert len(bb)==p['bytes'] and H(bb)==p['sha256']
pack=unpack(bb);assert len(pack)-1==p['members_sha_verified']
for n,b in pack.items():
 dest=cap/n;dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists();dest.write_bytes(b)
provenance=json.loads(pack['ORIGINAL-DONOR-PROVENANCE.json']);assert len(provenance['raw_members'])==44
for target,rec in provenance['raw_members'].items():assert H(pack[target])==rec['raw_SHA256'] and len(pack[target])==rec['bytes']
basepins=json.loads(pack['R4-EXACT-25-BASE-RAW.json']);assert len(basepins)==25
restored={}
for obj in index['prior_r4_exact']:
 b=get(obj['commit'],obj['path'])
 if obj['base64']:b=base64.b64decode(b''.join(b.split()),validate=True)
 assert len(b)==obj['bytes'] and H(b)==obj['sha256'],obj['name']
 fs=unpack(b)
 for n,raw in fs.items():
  if not re.fullmatch(r'(raw|accepted)/[A-Za-z0-9_]+\.olean',n):continue
  stem=pathlib.PurePosixPath(n).stem
  if stem not in basepins:continue
  pins=basepins[stem]
  assert len(raw)==pins['bytes'] and H(raw)==pins['sha256'],stem
  if stem in restored:assert restored[stem]==raw,stem
  restored[stem]=raw
 if obj['name']=='base14-r2':
  for n,key in [('all-actual-standard-and-runtime-facets-r2.tsv.gz','base_gz_SHA'),('mathlib-cache-roots.txt','base_roots_SHA')]:
   assert H(fs[n])==index['standard'][key];(cap/'base'/n).write_bytes(fs[n])
 print('EXACT_PRIOR_R4_ARCHIVE',obj['name'],len(fs)-1,flush=True)
assert set(restored)==set(basepins),(set(basepins)-set(restored),set(restored)-set(basepins))
for n,raw in restored.items():(cap/'base'/'raw'/(n+'.olean')).write_bytes(raw)
print('EXACT_PRIOR_R4_RAW',len(restored),'OLD_DONOR_RAW',len(provenance['raw_members']),flush=True)
FETCH

# Actual fixed runtime and mathlib, full 3698 standard+runtime facets checked.
ML=0df444a360eaa60ab8c11dca51a86af692955474; LVER=4.33.1
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 320 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o runtime.tar.zst
printf '%s  runtime.tar.zst\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 | sha256sum -c - | tee "$W/results/runtime-archive-sha.log"
timeout 180 tar --zstd -xf runtime.tar.zst
fixed_bin="$W/lean-$LVER-linux/bin";export PATH="$fixed_bin:$PATH" LEAN_NUM_THREADS=1
"$fixed_bin/lean" --version | tee "$W/results/runtime-lean-version.txt"
grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)' "$W/results/runtime-lean-version.txt"
git init -q mathlib;git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 250 git -C mathlib fetch -q --depth=1 --no-tags origin "$ML"
git -C mathlib checkout -q --detach FETCH_HEAD;test "$(git -C mathlib rev-parse HEAD)" = "$ML"
cd "$W/mathlib"
printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c - | tee "$W/results/mathlib-manifest-pin.log"
mapfile -t DIRECT < <(cat "$W/cap/base/mathlib-cache-roots.txt" "$W/cap/additional-mathlib-cache-roots.txt" | LC_ALL=C sort -u)
(( ${#DIRECT[@]} > 0 ))
timeout 800 lake exe cache get "${DIRECT[@]}"
git diff --exit-code -- lake-manifest.json lean-toolchain
LP=$(lake env printenv LEAN_PATH);export STDPATH=$(python3 -c 'import os,sys;print(":".join(os.path.realpath(p) for p in sys.argv[1].split(":") if p))' "$LP")
RV="$W/lean-$LVER-linux/lib/lean";export RV
python3 - "$W" <<'STDVERIFY' | tee "$W/results/standard-facets.log"
import os,sys,pathlib,hashlib,gzip,json
w=pathlib.Path(sys.argv[1]);cap=w/'cap';idx=json.loads((w/'pinned-index.json').read_text())
lp=[pathlib.Path(x).resolve() for x in os.environ['STDPATH'].split(':') if x]+[pathlib.Path(os.environ['RV']).resolve()]
core=pathlib.Path(os.environ['RV']).resolve()
def label(p):
 if p==core:return 'lean-runtime'
 parts=p.parts
 if '.lake' in parts and 'packages' in parts:return 'mathlib-package:'+parts[parts.index('packages')+1]
 if p.as_posix().endswith('/mathlib/.lake/build/lib/lean'):return 'mathlib-main'
 return 'other'
lookup={};rows=set();matched=absent=0
old=gzip.open(cap/'base'/'all-actual-standard-and-runtime-facets-r2.tsv.gz','rt').read().splitlines()
new=(cap/'EXTRA-SEVEN-STANDARD-FACETS.tsv').read_text().splitlines();assert len(new)==42
for row in old+new:
 n,provider,ext,sz,h=row.split('\t');assert (n,ext) not in rows;rows.add((n,ext))
 provider={'runtime':'lean-runtime','mathlib':'mathlib-main'}.get(provider,provider)
 if n not in lookup:
  rel=n.replace('.','/')+'.olean';p=next((d for d in lp if (d/rel).is_file()),None)
  assert p and label(p)==provider,(n,p,provider)
  lookup[n]=p/rel
 p=lookup[n].with_suffix(ext)
 if sz=='-':
  assert not p.exists(),(n,ext);absent+=1;continue
 assert p.is_file() and p.stat().st_size==int(sz)
 with p.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h,(n,ext)
 matched+=1
wanted=set((cap/'ALL-3698-STANDARD-REQUIRED.txt').read_text().splitlines())
assert set(lookup)==wanted and len(wanted)==idx['standard']['modules']
assert matched==idx['standard']['all_present_facets'] and absent==0,(matched,absent)
print('EXACT_FIXED_STANDARD_RUNTIME_MODULES',len(lookup),'PRESENT_FACETS',matched,'ABSENT_FACETS',absent,flush=True)
STDVERIFY
awk '/^MemAvailable:/{ok=($2>=7532768)} END{exit !ok}' /proc/meminfo
CAP="$W/cap";R="$W/results"
export LEAN_PATH="$R:$CAP/base/raw:$STDPATH:$RV" LEAN_KERNEL_PATH="$R:$CAP/base/raw:$STDPATH:$RV"
export H3_VERIFIED_REAL_PROVIDERS="$R:$CAP/base/raw:$STDPATH:$RV"
cd "$CAP"
gen=KernelSelectActualOriginalFreeNativePrecutAndCutsOnExactU2R4Dec28
sel=SelectedActualOriginalFreeNativePrecutAndCutsOnExactU2R4Dec28
m=OneGenuineFullWidthFreeNativePrecutAndItsSelectedZeroPrivateSenderAndReceiverDirectionsAllUseTheSameOriginalRawAnchorAndFreeArrayDec28R2
a=AuditActualOriginalFullFreePrelandR2ExactThreeTypesAndSixAxiomsDec28
if ! /usr/bin/time -v timeout 150 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$gen.lean" > "$R/GENERATOR-STRICT.log" 2>&1; then tail -120 "$R/GENERATOR-STRICT.log";exit 71;fi
if ! /usr/bin/time -v timeout 360 "$fixed_bin/lean" -j1 -M3350 --run "$gen.lean" parent-imports.txt R4-EXACT-BASE-AND-44-ORIGINAL-DONOR-MODULES.tsv requested-original-exact-declarations.txt base-original-names.txt "$sel" "$R/$sel.olean" > "$R/SELECTED-KERNEL-REPLAY.log" 2>&1; then tail -140 "$R/SELECTED-KERNEL-REPLAY.log";exit 72;fi
grep -F 'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE ' "$R/SELECTED-KERNEL-REPLAY.log"
if ! /usr/bin/time -v timeout 240 "$fixed_bin/leanchecker" -v "$sel" > "$R/SELECTED-INDEPENDENT-K.log" 2>&1;then tail -100 "$R/SELECTED-INDEPENDENT-K.log";exit 73;fi
grep -F "replaying $sel" "$R/SELECTED-INDEPENDENT-K.log"
cp "$gen.lean" "$m.lean" "$a.lean" requested-original-exact-declarations.txt "$R/"
cp "$W/pinned-index.json" "$R/exact-donor-and-standard-index.json"
cp ORIGINAL-DONOR-PROVENANCE.json R4-EXACT-25-BASE-RAW.json "$R/"
cd "$R"
{
 printf 'import %s\n' "$sel"
 while IFS= read -r n;do test -z "$n" || printf '#print axioms %s\n' "$n";done < requested-original-exact-declarations.txt
} > AuditExactSelectedOldFreeNativeRootsDec28.lean
if ! /usr/bin/time -v timeout 180 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false AuditExactSelectedOldFreeNativeRootsDec28.lean > SELECTED-AXIOMS.log 2>&1;then tail -100 SELECTED-AXIOMS.log;exit 74;fi
python3 - <<'OLD_AUDIT'
import re,json
from pathlib import Path
s=Path('SELECTED-AXIOMS.log').read_text();assert 'sorryAx' not in s
found={};allowed={'propext','Classical.choice','Quot.sound'}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip() for x in a.split(',') if x.strip()];assert set(v)<=allowed and n not in found;found[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==set(Path('requested-original-exact-declarations.txt').read_text().splitlines());Path('selected-axioms.json').write_text(json.dumps(found,indent=2)+'\n')
OLD_AUDIT
printf '%s  %s\n%s\n%s\n' "$script_sha" "$CAPSULE_PATH" "$CAPSULE_COMMIT" "$CAPSULE_ID" > CAPSULE-PIN.txt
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
# Return independent selected old raw immediately. It remains accepted if
# any distinct new normal-frontend proof later has a typing error.
early="$W/early";mkdir "$early"
cp "$sel.olean" "$sel.olean.selected.tsv" "$sel.olean.compared.tsv" "$gen.lean" \
 GENERATOR-STRICT.log SELECTED-KERNEL-REPLAY.log SELECTED-INDEPENDENT-K.log \
 AuditExactSelectedOldFreeNativeRootsDec28.lean SELECTED-AXIOMS.log selected-axioms.json \
 requested-original-exact-declarations.txt exact-donor-and-standard-index.json R4-EXACT-25-BASE-RAW.json ORIGINAL-DONOR-PROVENANCE.json \
 CAPSULE-PIN.txt standard-facets.log runtime-lean-version.txt runtime-archive-sha.log mathlib-manifest-pin.log "$early/"
(cd "$early";find . -maxdepth 1 -type f -printf '%f\n' | LC_ALL=C sort | while IFS= read -r f;do sha256sum "$f";done > "$W/early-sums";cp "$W/early-sums" SHA256SUMS
outname=H3-Actual-Original-Free-Row-Native-Pzero-Selected-Old-Roots-On-Checked-U2-R4-Kernel-Replay-Independent-K-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
# Distinct genuinely new frontend proof, no recompile of accepted R4.
if ! /usr/bin/time -v timeout 240 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > FRONTEND-STRICT.log 2>&1;then tail -160 FRONTEND-STRICT.log;exit 75;fi
if ! /usr/bin/time -v timeout 180 "$fixed_bin/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$a.lean" > FRONTEND-EXACT-TYPE-AXIOMS.log 2>&1;then tail -140 FRONTEND-EXACT-TYPE-AXIOMS.log;exit 76;fi
python3 - <<'NEW_AUDIT'
import re,json
from pathlib import Path
s=Path('FRONTEND-EXACT-TYPE-AXIOMS.log').read_text();assert 'sorryAx' not in s
ns='RectangularH3.Gale.Actual6110.'
names=['nativeFreeFullWidthCoordDec28','nativeFreeFullWidthOwnerReadDec28','actual_full_width_free_bank_before_any_pzero_roster_owns_the_same_all_original_owner_slots_dec28','nativeFreeActualAnchorRowsDec28','every_chosen_actual_free_native_plane_is_cut_by_one_original_anchor_array_and_all_the_same_free_columns_dec28','actual_full_width_free_pzero_preland_at_one_original_free_table_has_the_full_receiver_and_all_sender_directions_and_one_exact_raw_cut_dec28']
wanted={ns+n for n in names};allowed={'propext','Classical.choice','Quot.sound'};found={}
for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S):
 v=[x.strip() for x in a.split(',') if x.strip()];assert set(v)<=allowed and n not in found;found[n]=v
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):assert n not in found;found[n]=[]
assert set(found)==wanted,(set(found)-wanted,wanted-set(found))
Path('FRONTEND-VERIFIED-3-EXACT-TYPE-EXAMPLES-6-AXIOMS.json').write_text(json.dumps({'exact_types':3,'axioms':found,'official_effect':'none until actual common regular marks and recovery'},indent=2)+'\n')
NEW_AUDIT
if ! /usr/bin/time -v timeout 240 "$fixed_bin/leanchecker" -v "$m" > FRONTEND-INDEPENDENT-K.log 2>&1;then tail -100 FRONTEND-INDEPENDENT-K.log;exit 77;fi
grep -F "replaying $m" FRONTEND-INDEPENDENT-K.log
# The final delta contains only new frontend result + receipt and exact
# selected parent raw hash (the full parent was returned separately above).
last="$W/new-frontend";mkdir "$last"
cp "$m.olean" "$m.lean" "$a.lean" FRONTEND-STRICT.log FRONTEND-EXACT-TYPE-AXIOMS.log \
 FRONTEND-VERIFIED-3-EXACT-TYPE-EXAMPLES-6-AXIOMS.json FRONTEND-INDEPENDENT-K.log CAPSULE-PIN.txt exact-donor-and-standard-index.json "$last/"
sha256sum "$sel.olean" > "$last/EXACT-SELECTED-PARENT-SHA256.txt"
(cd "$last";find . -maxdepth 1 -type f -printf '%f\n' | LC_ALL=C sort | while IFS= read -r f;do sha256sum "$f";done > "$W/final-sums";cp "$W/final-sums" SHA256SUMS
outname=H3-Actual-Full-Free-Row-Original-Preland-Zero-Private-Sender-Rank-Receiver-And-All-Anchors-Strict-Type-Independent-K-Dec28.tar.xz
artifact="$W/$outname";tar -cJf "$artifact" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit_verified_return "$artifact" "$outname")
