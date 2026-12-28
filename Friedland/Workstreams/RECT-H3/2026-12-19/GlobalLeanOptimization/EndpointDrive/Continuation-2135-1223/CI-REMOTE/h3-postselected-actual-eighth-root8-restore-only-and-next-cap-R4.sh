#!/usr/bin/env bash
set -euo pipefail
umask 077
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
test "$(sha256sum "$(readlink -f "$0")" | cut -d' ' -f1)" = "$CAPSULE_SHA"
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
test "$CAPSULE_PATH" = "$root/CI-REMOTE/h3-postselected-actual-eighth-root8-restore-only-and-next-cap-R4.sh"
work=$(mktemp -d "$RUNNER_TEMP/h3-u4-native-six-eighth.XXXXXXXX")
cd "$work"
mkdir input base-input rt data-parts
df -k "$work"; grep -E '^Mem(Total|Available):' /proc/meminfo
# Actual standard runner was measured over 84GB. Do not start if runner
# lacks room to hold exact 5GiB native + pinned standard + runtime/cache.
test "$(df -Pk "$work" | awk 'END {print $4}')" -ge 14680064
get() { curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time "${3:-120}" "$1" -o "$2"; }
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
# Mathematical verification never receives the final publisher credential.
test -z "${GITHUB_TOKEN:-}" && test -z "${GH_TOKEN:-}" && test -z "${H3_RESULT_TOKEN:-}"
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
cap_hook="$work/after-verified-eighth-exact-original-FA949-FB5618-kernel-direct-final-r11-staged-dec28.sh"
grid_hook="$work/after-actual-native-root-existing-TwoLite40-direct-grid-r4-staged-dec28.sh"
get "$raw/61ddb1afe725aaed5291aab407d42f3caca04acf/$root/CI-REMOTE/after-verified-eighth-exact-original-FA949-FB5618-kernel-direct-final-r11-staged-dec28.sh" "$cap_hook"
printf '%s  %s\n' 'e7396daacd6c0d7379d405eaf3f8fb6d72121b2ccf2b067e19e4dc34226fd656' "$cap_hook" | sha256sum -c -
get "$raw/06d021d6ab934e56090ef8807dd22304de47dc56/$root/CI-REMOTE/after-actual-native-root-existing-TwoLite40-direct-grid-r4-staged-dec28.sh" "$grid_hook"
printf '%s  %s\n' 'ab10737946b22e21cc3444d453a76e2df03019be83d9fa3a3a74d3da8eebf455' "$grid_hook" | sha256sum -c -
# Complete shell packaging dry-run BEFORE the bulk native archive restore:
# every embedded source/inner SHA manifest and selector's actual self-check.
python3 - "$cap_hook" "$grid_hook" <<'STATIC_HOOK_PREFLIGHT'
from pathlib import Path
import sys,hashlib,base64,io,tarfile,json,re
cap=Path(sys.argv[1]).read_bytes();grid=Path(sys.argv[2]).read_bytes()
h=lambda b:hashlib.sha256(b).hexdigest()
def heredoc(raw,mark):
 marker=("<<'"+mark+"'\n").encode()
 assert raw.count(marker)==1,mark
 return raw.split(marker,1)[1].split(("\n"+mark).encode(),1)[0]+b"\n"
def verified_archive(b,expected):
 assert h(b)==expected
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz') as z:
  names={m.name for m in z.getmembers()}
  assert len(names)==len(z.getmembers()) and all(m.isfile() and Path(m.name).name==m.name for m in z.getmembers())
  got={}
  for line in z.extractfile('SHA256SUMS').read().decode().splitlines():
   sha,n=line.split('  ',1);bb=z.extractfile(n).read();assert h(bb)==sha,n;got[n]=bb
  assert set(got)==names-{'SHA256SUMS'}
  return got
b64=cap.split(b"<<'PINNED-CAP-SOURCE' > \"$W/cap-source-pins.tar.xz\"\n",1)[1].split(b"\nPINNED-CAP-SOURCE",1)[0]
outer=verified_archive(base64.b64decode(b64),'9b83ca0a5fb2d892e86657e05c3d900044e75e8cf233f3d02836e56106c17adf')
inner=verified_archive(outer['H3-Current-Native-FA949-FB5618-Caps-Intersection-Exact-Quick59-Caps52-Custody-Source-Only-Dec28.tar.xz'],'a74308a73a6c3b3879e6786579404e2d2ac6935b0044e4ceec12aa7dbc1c45ca')
assert len(outer)==5 and len(inner)==4
assert h(outer['exact-external-cap-related-donor-plan.json'])=='dc67c06c10c46cdfab0cb35888bde829c155ff1c305a4272de6f5f86874d6da0'
sel=heredoc(cap,'KERNEL_GEN_EOF')
actual_inner_check=cap.split(b"\nKERNEL_GEN_EOF\n",1)[1].splitlines()[0]
expected='f4c15e5eb135393fa077e46af4290f31a5a20f8d735efad1acfd0b89011ee283'
assert len(sel)==7613 and h(sel)==expected and expected.encode() in actual_inner_check
assert b'16f10aa5b099abcdd5d1c992101e8fe54f6abdf712437c77c462b5516faae231' not in actual_inner_check
for raw,mark,expected in [
 (cap,'FINAL_CAP_GENERATOR_EOF','83120778770fdbf03cc86c2750a01eaeaeac15c3ec67f2ec782cf16bf9ab623e'),
 (cap,'FINAL_CAP_RAW_AUDIT_EOF','79718920fa71d6e1a6d255e4672a00a1daa06048f6ced0a1dc5a4f20f1d853fa'),
 (grid,'GEN_EOF','ca8d4613811fffe9337ba3e4cd3e7c69f227287b14266eae4a9924bebe9f48d5'),
 (grid,'AUD_EOF','fface2927f027ae4cd53eefcb313b106475090f01aa03d20dfd0acbc73a40f94')]:
 assert h(heredoc(raw,mark))==expected,mark
pins=json.loads(heredoc(grid,'PINS'));assert len(pins)==7 and sum(len(x['raw']) for x in pins)==10
for x in pins:assert re.fullmatch('[0-9a-f]{40}',x['commit']) and re.fullmatch('[0-9a-f]{64}',x['archive_sha']) and all(re.fullmatch('[0-9a-f]{64}',y) for y in x['raw'].values())
print("ACTUAL_ALL_EMBEDDED_CAP_GRID_SOURCES_AND_NESTED_HASH_MANIFESTS_DRY_RUN_OK")
STATIC_HOOK_PREFLIGHT
# Protect the unique destination against accidental duplicate math.
expected_manifest="$raw/research/rect-h3-global-lean-plan-20261219/$root/CI-REMOTE/Returns/NativeCaps949-5618-After-Exact-Eighth-0e2a68769c7744df390e15970f4f05ba910a6f19aa85b34b186a2ac7443a9e2d/manifest.json"
status=$(curl --proto '=https' --tlsv1.2 -sL --connect-timeout 30 --max-time 60 -o /dev/null -w '%{http_code}' "$expected_manifest")
test "$status" = 404

while read -r part bytes sha;do
    get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/$part" "data-parts/$part"
    test "$(wc -c < "data-parts/$part")" = "$bytes"
    printf '%s  data-parts/%s\n' "$sha" "$part" | sha256sum -c -
done <<'PARTS'
u4-native-six-eighth-external-data.tar.xz.part000 100000 46962ce20b6630d0059415eeb9053d93cf36f30f49794989b0b2bf7cfd311138
u4-native-six-eighth-external-data.tar.xz.part001 100000 9610e26ec31697d1873fa1311f4e028b076a39f077c356fe6ca59fa3ec80167e
u4-native-six-eighth-external-data.tar.xz.part002 100000 f87eb69e8866ada198b33f18c6c94e879013e96eb27f0adfc2e50bcfd7d04f16
u4-native-six-eighth-external-data.tar.xz.part003 100000 fae1aeb79687a9d1fce7ce3dcfff18d9a8bca49be8fb5d835b9ab8a31f764c26
u4-native-six-eighth-external-data.tar.xz.part004 100000 7daf5c8780f3a49107448a88bf42abb1347c3019a551df91e0812bb9a659d5ce
u4-native-six-eighth-external-data.tar.xz.part005 100000 0800d828ee6f9563f059e1b1e278f8ce4b42c0582ff3595b3ef7cd1d256ab9dd
u4-native-six-eighth-external-data.tar.xz.part006 100000 d28179ff336ada61f1720eb9d42077b4708409dad287f2bd2db6783dbd22b881
u4-native-six-eighth-external-data.tar.xz.part007 100000 58e49dd6d6650ff6e4f376cc0d352a57ec0723895547c450967f85ef3762ab6f
u4-native-six-eighth-external-data.tar.xz.part008 100000 30bad8dac0139e11273f1ee8733629e1f07cea5011931f2d3b044e4f8b71aa3b
u4-native-six-eighth-external-data.tar.xz.part009 30812 2c3fc68243a83d836d1c79a8d1703db8dd6d4bf7a7b853ed050daa23ab9cd0b9
PARTS
cat data-parts/u4-native-six-eighth-external-data.tar.xz.part* > native-data.tar.xz
printf '%s  native-data.tar.xz\n' 'b5ed166011aa6f91b8ed4f6b5a99f70790661a971f7aa0240afa80d92630c6e9' | sha256sum -c -
tar -xJf native-data.tar.xz -C input
(cd input;sha256sum -c INPUT-SHA256SUMS)
# Only confirmed missing native frontend supplemental facets of one helper:
# four immutable original P61 members, no generated/fabricated side object.
mkdir transport-r3
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-native-six-eighth-four-exact-original-facets-r3.tar.xz" native-facets-r3.tar.xz
printf '%s  native-facets-r3.tar.xz\n' 'aae745f1219b508be85f40b34a1307400b337cd93f56f1937a61542338ce75ad' | sha256sum -c -
tar -xJf native-facets-r3.tar.xz -C transport-r3
(cd transport-r3;sha256sum -c SHA256SUMS)
# R6 is DISTINCT old native root kernel-only plus seven external actual
# original module data and already accepted generic Eighth scope (no old replay).
mkdir reverse-r6 prior-scope-r5
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u4-native-six-eighth-reverse-selected-r6-data.tar.xz" reverse-r6-data.tar.xz
printf '%s  reverse-r6-data.tar.xz\n' '1c2886c38842d1caddf72bc106c5972171591faa17b8c77db6cc3dc10bc02306' | sha256sum -c -
tar -xJf reverse-r6-data.tar.xz -C reverse-r6
(cd reverse-r6;sha256sum -c SHA256SUMS)
# This transaction is strictly restore-only for the selected and literal
# root objects. No R6 generator, proof, or generic scope re-elaboration.
mkdir postroot-restore recovery-logs
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/h3-postselected-actual-eighth-root8-restore-only-data.tar.xz.b64.txt" postroot-restore-data.b64.txt
base64 -d postroot-restore-data.b64.txt > postroot-restore-data.tar.xz
printf '%s  postroot-restore-data.tar.xz\n' '095485c9e59d5683f09a2a26bb33be1c0438e5b1432c65caa323012322d04d6c' | sha256sum -c -
tar -xJf postroot-restore-data.tar.xz -C postroot-restore
(cd postroot-restore;sha256sum -c SHA256SUMS)
quiet_restore() {
 local name="$1";shift
 if ! "$@" > "recovery-logs/$name.log" 2>&1;then
   tail -c 3000 "recovery-logs/$name.log";return 1
 fi
 printf 'RESTORE_ONLY_OK %s %s %s\n' "$name" "$(wc -c < "recovery-logs/$name.log")" "$(sha256sum "recovery-logs/$name.log"|cut -d' ' -f1)"
}

scope_prior=H3-CI-R5-Actual-Original-Eighth-Generic-Fourth-Scope-Equivalence-Only-Dec28.tar.xz
get "$raw/1c0d8128916af149e691464d6e7b7bedebc6c6cb/$root/CI-REMOTE/Returns/161619254600-$scope_prior.b64.txt" prior-scope-r5.b64
base64 -d prior-scope-r5.b64 > "$scope_prior"
printf '%s  %s\n' '4fd8269e4ee84e2b974f28b000632f38a827984ba44227e72efd2b61a04befbe' "$scope_prior" | sha256sum -c -
tar -xJf "$scope_prior" -C prior-scope-r5
(cd prior-scope-r5;sha256sum -c SHA256SUMS)
printf '%s  %s\n' 'a155e1145b74c3fb086bc86aa998fe38f071b813d14f259d5de43c740c4b0bcc' prior-scope-r5/U4OriginalTrueEighthScopeEquivalenceOnlyOnItsUnchangedIndependentFourthPortDec28.olean | sha256sum -c -
cmp prior-scope-r5/receipt.json reverse-r6/prior-scope-r5-acceptance-receipt.json

# Restore only the prior exact standard pin table, not any previous proof run.
get "$raw/f0b3213c2e64d7192119f25475a0911adc86446d/$root/CI-REMOTE/u4-sharp-exact-capsule-data.tar.xz" fixed-base.tar.xz
printf '%s  fixed-base.tar.xz\n' '74a110762039a5e8835a6e8166e571cf9a9ebd4312777eb52825ac6e1f8151f1' | sha256sum -c -
tar -xJf fixed-base.tar.xz -C base-input ./standard-pins.tsv.gz
printf '%s  base-input/standard-pins.tsv.gz\n' '7a0513aab66fd233cc5a57ec0d7d633f76bb08a9328da842eb67066682a3b34c' | sha256sum -c -
# Original official Lean4.33.1 and Mathlib pin. No secrets and no private cache.
asset=lean-4.33.1-linux.tar.zst
get "https://github.com/leanprover/lean4/releases/download/v4.33.1/$asset" "$asset" 900
printf '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  %s\n' "$asset" | sha256sum -c -
tar --zstd -xf "$asset" -C rt
export LEAN_FIXED_BIN="$work/rt/lean-4.33.1-linux/bin"
export PATH="$LEAN_FIXED_BIN:$PATH"
test -x "$LEAN_FIXED_BIN/leanchecker"
lean --version | grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
unset LEAN_PATH LEAN_KERNEL_PATH
# Source-only official runtime preflight of precisely the corrected old
# selector before bulk Mathlib/native hydration. No old proof is generated.
mkdir selector-preflight
python3 - "$cap_hook" <<'SELECTOR_PREFLIGHT'
from pathlib import Path
import sys,hashlib
p=Path(sys.argv[1]);raw=p.read_bytes()
marker=b"cat > \"$gen.lean\" <<'KERNEL_GEN_EOF'\n"
assert raw.count(marker)==1
source=raw.split(marker,1)[1].split(b"\nKERNEL_GEN_EOF",1)[0]+b"\n"
assert len(source)==7613 and hashlib.sha256(source).hexdigest()=="f4c15e5eb135393fa077e46af4290f31a5a20f8d735efad1acfd0b89011ee283"
Path("selector-preflight/SelectOnlyExactExternalCapsOnActualNativeParentKernelAuditDec28R10.lean").write_bytes(source)
SELECTOR_PREFLIGHT
awk '/^MemAvailable:/{ok=($2>=7500000)} END{exit !ok}' /proc/meminfo
if ! /usr/bin/time -v timeout 180 "$LEAN_FIXED_BIN/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false selector-preflight/SelectOnlyExactExternalCapsOnActualNativeParentKernelAuditDec28R10.lean > recovery-logs/actual-selector-r10-preflight-strict.log 2>&1;then
 tail -100 recovery-logs/actual-selector-r10-preflight-strict.log;exit 81
fi
printf 'ACTUAL_SELECTOR_R10_STRICT_PREFLIGHT_SUCCESS %s\n' "$(sha256sum recovery-logs/actual-selector-r10-preflight-strict.log | awk '{print $1}')"

git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
git -C mathlib fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib checkout -q --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib; printf '%s\n' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03  lake-manifest.json' | sha256sum -c -)
mapfile -t front < <(python3 -c 'import gzip,json; print("\n".join(json.load(gzip.open("input/exact-native-provider-plan.json.gz"))["standard_frontier"]))')
test "${#front[@]}" = 18
(cd mathlib; lake exe cache get "${front[@]}" > "$work/recovery-logs/mathlib-cache.log" 2>&1) || { tail -c 3000 "$work/recovery-logs/mathlib-cache.log";exit 1; }
export STANDARD_LP="$(cd mathlib && lake env printenv LEAN_PATH):$work/rt/lean-4.33.1-linux/lib/lean"
test -n "$STANDARD_LP"
quiet_restore exact-standard-facet-restore python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3.py standard
# Restore the exact current official and old accepted raw without any Lean recheck.
quiet_restore exact-native-original-archive-restore python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3.py restore
python3 - > recovery-logs/original-four-native-facets.log <<'FACETS'
import pathlib,json,hashlib
D=pathlib.Path('transport-r3');O=pathlib.Path('objects')
p=json.loads((D/'native-four-facets-original-custody-and-actual-restore-diagnostic.json').read_text())
h=lambda b:hashlib.sha256(b).hexdigest()
assert p['actual_old_native_module_count']==7739 and len(p['actual_old_native_side_facets'])==4
assert h((O/'H3ConjHelperSlim2135.olean').read_bytes())==p['actual_old_native_primary_raw']
for d in p['actual_old_native_side_facets']:
    assert d['module']=='H3ConjHelperSlim2135'
    n=d['name'];b=(D/n).read_bytes()
    assert len(b)==d['bytes'] and h(b)==d['sha256']
    with (O/n).open('xb') as f:f.write(b)
    assert h((O/n).read_bytes())==d['sha256']
    print('ORIGINAL NATIVE SIDE FACET EXACT',n,len(b),d['sha256'])
FACETS

df -k "$work"; grep -E '^Mem(Total|Available):' /proc/meminfo

# Exact original actual byte-identical published selected dependency, then
# exact already verified literal8 raw. No mathematical repetition.
python3 postroot-restore/restore-only-published-selected-and-existing-literal-eighth-without-reproof-dec28.py   9ccf8e594018c543e3288ccba61bb629612d80c1   0f847013c7fc0f994472d86f7b79ae398469dc8f76b3595ac5a705b25aa37535   "$work/objects" "$work/restored-root8-evidence"
# Actual prior successful root8 fresh physical import/type/axiom and K receipts
# were recovered byte-for-byte from 161671894210, where the original selector
# alone later hit a parser error. Read back that accepted receipt unchanged.
# This runner hydrates the same exact raw objects and facets (all SHA checked);
# no old mathematical proof or root8 audit/K is repeated. The cap selector
# imports the actual root8 and new final root has its own independent K.
root8_receipt_archive=H3-Exact-Git-Restored-Selected-Literal-Eighth-Native-Root8-Remote-Fresh-Type-Axioms-Independent-K-Dec28.tar.xz
get "$raw/3d616d5634039a732616f7fcb8e1b0aa071ce600/$root/CI-REMOTE/Returns/161671894210-$root8_receipt_archive.b64.txt" accepted-root8-fresh-receipt.b64.txt
base64 -d accepted-root8-fresh-receipt.b64.txt > "$root8_receipt_archive"
test "$(wc -c < "$root8_receipt_archive")" = 13688
printf '%s  %s\n' 'db7be63e8c7f1646b5be72e28beb78147860de583ecce779e7c7e9995cfec44f' "$root8_receipt_archive" | sha256sum -c -
python3 - "$root8_receipt_archive" <<'ROOT8_RECEIPT'
import pathlib,hashlib,json,tarfile,sys
p=pathlib.Path(sys.argv[1]);h=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(p,'r:xz') as z:
 names={m.name for m in z.getmembers()}
 assert len(names)==16 and all(m.isfile() and pathlib.Path(m.name).name==m.name for m in z.getmembers())
 got={}
 for line in z.extractfile('SHA256SUMS').read().decode().splitlines():
  sha,name=line.split('  ',1);b=z.extractfile(name).read();assert h(b)==sha;got[name]=b
 assert set(got)==names-{'SHA256SUMS'} and len(got)==15
 r=json.loads(got['receipt.json'])
 assert r['raw_sha256']=='0e2a68769c7744df390e15970f4f05ba910a6f19aa85b34b186a2ac7443a9e2d'
 assert r['selected_raw_sha256']=='abdbf4fea326ac1fdda2254c19b00ede7f474cabf801435a1b512197871c8cfb'
 assert r['fresh_independent_root8_import_exact_type_axioms'] and r['independent_root8_K'] and r['no_old_proof_recomputed']
 assert h(got['remote-fresh-root8-exact-kernel-type-and-axioms.log'])=='42c3a7da1848c694b17013cfe3b73a68252cb3cacd25ee011bc51394a84605fb'
 assert h(got['remote-fresh-root8-independent-K.log'])=='bee1c04d33cae697c550d4092ddee9154bcb201c41be899c088271eef7c28387'
 print('ACTUAL_PREVIOUS_ROOT8_FRESH_RECEIPT_REMOTE_READBACK_15_OF_15_NO_AUDIT_REPLAY',h(p.read_bytes()))
ROOT8_RECEIPT
export H3_ACTUAL_NATIVE_OBJECTS="$work/objects"
export H3_ACTUAL_EIGHTH_ROOT_RAW_SHA=0e2a68769c7744df390e15970f4f05ba910a6f19aa85b34b186a2ac7443a9e2d
export H3_ACTUAL_EIGHTH_ROOT_RAW_PATH="$H3_ACTUAL_NATIVE_OBJECTS/NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28.olean"
export H3_ACTUAL_LATEST_SIX_MODULE=NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28
export H3_ACTUAL_LATEST_SIX_ROOT_MODULE="$H3_ACTUAL_LATEST_SIX_MODULE"
export H3_ACTUAL_LATEST_SIX_ROOT_RAW_PATH="$H3_ACTUAL_EIGHTH_ROOT_RAW_PATH"
export H3_ACTUAL_LATEST_SIX_ROOT_RAW_SHA="$H3_ACTUAL_EIGHTH_ROOT_RAW_SHA"
export H3_ACTUAL_LATEST_SIX_ROOT_THEOREM="RectangularH3.Backwards107.YearEnd.NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28.exactCurrent"
export H3_ACTUAL_POOL_ARCHIVES="$work/archives"
test -f "$H3_ACTUAL_POOL_ARCHIVES/H3_ProofPool63_1.tar.zst"
test -f "$H3_ACTUAL_POOL_ARCHIVES/H3_ProofPool63_2.tar.zst"
# Actual R2 remote strict generator/audit receipts were accepted for both
# cap and Grid. Preserve independently verified stages in one runner for
# the final audited append-only publisher, not via oversized job stdout.
export H3_ACTUAL_CAP_PUBLISH_STAGE_DIR="$RUNNER_TEMP/h3-native-fa949-fb5618-actual-publish-stage-1228"
mkdir "$H3_ACTUAL_CAP_PUBLISH_STAGE_DIR"
cp "$work/H3-Exact-Git-Restored-Selected-Literal-Eighth-Native-Root8-Remote-Fresh-Type-Axioms-Independent-K-Dec28.tar.xz" "$H3_ACTUAL_CAP_PUBLISH_STAGE_DIR/"
cat > "$H3_ACTUAL_CAP_PUBLISH_STAGE_DIR/pinned-actual-cap-source-and-parent.json" <<'PINNED_CAP_AND_GRID'
{"hook_sha256":"e7396daacd6c0d7379d405eaf3f8fb6d72121b2ccf2b067e19e4dc34226fd656","cap_source_commit":"61ddb1afe725aaed5291aab407d42f3caca04acf","grid_hook_sha256":"ab10737946b22e21cc3444d453a76e2df03019be83d9fa3a3a74d3da8eebf455","grid_source_commit":"06d021d6ab934e56090ef8807dd22304de47dc56","eighth_raw_sha256":"0e2a68769c7744df390e15970f4f05ba910a6f19aa85b34b186a2ac7443a9e2d","eighth_selected_raw_sha256":"abdbf4fea326ac1fdda2254c19b00ede7f474cabf801435a1b512197871c8cfb","actual_verified_generators_prior_commit":"65d6aae8","no_token_in_math":true,"root8_prior_fresh_receipt_commit":"3d616d5634039a732616f7fcb8e1b0aa071ce600","root8_prior_fresh_receipt_sha256":"db7be63e8c7f1646b5be72e28beb78147860de583ecce779e7c7e9995cfec44f","root8_audit_and_K_already_verified_job":161671894210,"root8_audit_and_K_recomputed_in_this_runner":false,"selector_R10_strict_preflight_before_bulk_restore":true}
PINNED_CAP_AND_GRID
# If any actual later step fails, the outer workflow's separate publisher
# may preserve only independently accepted already-staged archives.
source "$cap_hook"
test "$H3_ACTUAL_LATEST_SIX_MODULE" = NativeSixAfterExactOriginalA949B5618AndTheVerifiedEighthOnTheSameRootDec28
test -s "$H3_ACTUAL_LATEST_SIX_ROOT_RAW_PATH"
printf '%s  %s\n' "$H3_ACTUAL_LATEST_SIX_ROOT_RAW_SHA" "$H3_ACTUAL_LATEST_SIX_ROOT_RAW_PATH"|sha256sum -c -
# Optional original local physical Grid proof, strictly after actual caps.
# This does NOT close a finite input or alter the official native cap root.
source "$grid_hook"

