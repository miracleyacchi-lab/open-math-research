#!/usr/bin/env bash
# Actual native original route / weighted paired head. Selected 34 exact prior raw only.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "$CAPSULE_ID" = 'fb-d0-r3-remaining21-conditional'
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
DATA_COMMIT=80b25efc174c1dd190fbfffe722e6e26db227f3b
[[ "$DATA_COMMIT" =~ ^[0-9a-f]{40}$ ]]
export DATA_COMMIT
DROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE'
export DROOT
W=$(mktemp -d "$RUNNER_TEMP/h3-native-fb-d0-route-pair.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
cd "$W"
awk '/^MemAvailable:/{seen=1;if($2<7000000)bad=1}END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit ($4<6000000)}'
printf 'capsule=%s commit=%s path=%s script_sha=%s data_commit=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$DATA_COMMIT" | tee fixed-pins.log
cat > transport.json <<'META_EOF'
{
  "archive": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz",
  "archive_sha256": "34e8206964a6bc3fefdfb8c66ea52db3236c877cd5b2ff00b6ebcd5686545840",
  "archive_bytes": 2255232,
  "parts": [
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part00.b64.txt",
      "text_bytes": 666669,
      "text_sha256": "d5be84fdc2e57a4c207a86fa3742a172170b787a0270623c31ac71fab94f8ceb",
      "raw_bytes": 500000,
      "raw_sha256": "72fda0e0ea4899be1550019278f288591ffb81169d6f4f6de6cdb76287f0c7cc"
    },
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part01.b64.txt",
      "text_bytes": 666669,
      "text_sha256": "d4d49c47c48c09b1a30f18ac741a2eebd1f4694ee5dc8e6b87bb8e0be52ec54f",
      "raw_bytes": 500000,
      "raw_sha256": "3f4bc931c1f52190f2b70689481f8b91face3faae9e85cda3364908cbe53cf8d"
    },
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part02.b64.txt",
      "text_bytes": 666669,
      "text_sha256": "685d90819d81790c70b7374195c689d3aabda90dd1386d40823b5f0d22fcc5ea",
      "raw_bytes": 500000,
      "raw_sha256": "c5e1d386b912ab2cdabcd23387e28adb4c84a71ef1fa2d1cc522e84dc2f77d47"
    },
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part03.b64.txt",
      "text_bytes": 666669,
      "text_sha256": "6adbfd23cffc817bee361fe05f4f9deb27b32bbf23d1e92fd81ba6c051c553ed",
      "raw_bytes": 500000,
      "raw_sha256": "c20fb4bc33d3783ae6d64c1fd58334de4c25dd6b3b33bf2b6c5f36919a498ac8"
    },
    {
      "name": "H3-FB-D0-26-Named-Routes-And-15-Paired-Grade-One-Exact-Original-34-Physical-Parents-Eight-New-Sources-PENDING-Dec29.tar.xz.part04.b64.txt",
      "text_bytes": 340313,
      "text_sha256": "05b79accd0726d1d5e897ade46096d22cf54d4a8890af79d06d6dcde526e76de",
      "raw_bytes": 255232,
      "raw_sha256": "cf5ddb16256dbf9592767bd9b5cc819236d301e5fd9d96179710ca2ecf67a700"
    }
  ],
  "status": "SOURCE-ONLY no new accepted Lean"
}
META_EOF
python3 - <<'PY' | tee exact-old-data-transport.log
import os,hashlib,pathlib,base64,json,subprocess,tarfile
m=json.load(open('transport.json')); pieces=[]
for x in m['parts']:
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+os.environ['DATA_COMMIT']+'/'+os.environ['DROOT']+'/'+x['name']
 p=pathlib.Path(x['name'])
 subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
 b=p.read_bytes();assert len(b)==x['text_bytes'] and hashlib.sha256(b).hexdigest()==x['text_sha256'],x['name']
 d=base64.b64decode(b.strip(),validate=True);assert len(d)==x['raw_bytes'] and hashlib.sha256(d).hexdigest()==x['raw_sha256']; pieces.append(d)
 print('exact immutable data part',x['name'],x['text_bytes'],x['text_sha256'])
raw=b''.join(pieces);assert len(raw)==m['archive_bytes'] and hashlib.sha256(raw).hexdigest()==m['archive_sha256']
p=pathlib.Path(m['archive']);p.write_bytes(raw)
dest=pathlib.Path('input');dest.mkdir()
with tarfile.open(p) as z:
 for x in z:
  q=pathlib.PurePosixPath(x.name);assert not q.is_absolute() and '..' not in q.parts and (x.isfile() or x.isdir()),q
 z.extractall(dest,filter='data')
print('exact archive',p.name,len(raw),m['archive_sha256'])
PY
(cd input; sha256sum -c SHA256SUMS)
cat > exact-r3-overlay-and-accepted-pins.json <<'PIN_EOF'
{
  "overlay": {
    "path": "H3-FB-D0-R3-Exact-Remaining-21-Only-Actual-Observed-Corrections-SOURCE-ONLY-Dec29.tar.xz.b64.txt",
    "commit": "SAME_AS_VERIFIED_CAPSULE_COMMIT",
    "raw_archive_bytes": 54460,
    "raw_archive_sha256": "22ca5f769858c16ae6007fa5e42025725b96b764b1079df370964eff3b00991c",
    "text_bytes": 72617,
    "text_sha256": "9ff99bf6772da4265765f3a65dae1160d37aba036e33478fa38d9b0be4fd4504"
  },
  "already_accepted_load_only": [
    {
      "module": "U5ActualLinearColumnCombinationsAtTheNonzeroOriginalPairParameterPreserveTheFullRankDec29",
      "path": "Returns/161900677065-H3-CI-FB-D0-Original-Route-Pair-U5ActualLinearColumnCombinationsAtTheNonzeroOriginalPairParameterPreserveTheFullRankDec29-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
      "commit": "4524ac5e9be2f608db8dca39dc8edc0688f584e2",
      "raw_archive_bytes": 22272,
      "raw_archive_sha256": "6696ec05714c7dc1d7476a2c41f822bdc199697dbfc49610b188271b3dfe2843",
      "text_bytes": 29697,
      "text_sha256": "03ec2c679178858b2797097f79a9a8c136b3eea10888d156d72f6db25775e9f1",
      "raw_olean_bytes": 45872,
      "raw_olean_sha256": "a09009949a3b733671091f11a3b1df1c2a78c1aed250bb4dffa823abb57e8bee"
    },
    {
      "module": "U5OneOriginalPolynomialMarkTableCombinesDisjointActualSingletonAndPairedSliceBlocksDec29",
      "path": "Returns/161900677065-H3-CI-FB-D0-Original-Route-Pair-U5OneOriginalPolynomialMarkTableCombinesDisjointActualSingletonAndPairedSliceBlocksDec29-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
      "commit": "4524ac5e9be2f608db8dca39dc8edc0688f584e2",
      "raw_archive_bytes": 26032,
      "raw_archive_sha256": "8420dab6a1939611d4d8d61446fff353c5b3b77ba5b55775099464996bf96254",
      "text_bytes": 34713,
      "text_sha256": "32de25112ec546d9becbbd3dedf9aaf807075270d61dbeb0c13fce445299a3fd",
      "raw_olean_bytes": 59912,
      "raw_olean_sha256": "eb8e07a55a9c014556ec13e9663994d8bdd633a9b34a8b51f84fac0a44caf461"
    },
    {
      "module": "U5OriginalFiniteNamedRouteCertificateForTrueLastD0OwnerWordDec28",
      "path": "Returns/161900677065-H3-CI-FB-D0-Original-Route-Pair-U5OriginalFiniteNamedRouteCertificateForTrueLastD0OwnerWordDec28-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
      "commit": "4524ac5e9be2f608db8dca39dc8edc0688f584e2",
      "raw_archive_bytes": 31928,
      "raw_archive_sha256": "a62b306ea522a3c832553eaa64b44bc5a444249d4abfa4d0e59215fc86701aaf",
      "text_bytes": 42573,
      "text_sha256": "8bbf36a78e80f9a3d7ae9bbcd8085fd832032314d3371a6631a06781d98a7479",
      "raw_olean_bytes": 100320,
      "raw_olean_sha256": "f3ff4f8dd5fecf6b770cfe227011f3c16365b85460012cf414b7e317239dceda"
    },
    {
      "module": "U5V24OriginalWeightedMonomialCollisionHeadForSingleOrPairedDestinationsDec29",
      "path": "Returns/161900677065-H3-CI-FB-D0-Original-Route-Pair-U5V24OriginalWeightedMonomialCollisionHeadForSingleOrPairedDestinationsDec29-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt",
      "commit": "4524ac5e9be2f608db8dca39dc8edc0688f584e2",
      "raw_archive_bytes": 62636,
      "raw_archive_sha256": "244567bb9f3db028c8769a6c845343f641ea81a48b9371742ee93ab638755c11",
      "text_bytes": 83517,
      "text_sha256": "54339a44764a15bc62b082cb6724b71f68ac891bc62d7e4c1fc006dd40774e8f",
      "raw_olean_bytes": 201088,
      "raw_olean_sha256": "5c85552a46f46e1fa58cad95faeca8d843e19c1f4e0ad644c3ee2ca980b44723"
    },
    {
      "module": "U5OriginalWeightedPairBlockHeadConsumesTheSameNativeFilteredJacobianAndRealGridDec29",
      "path": "Returns/161938019920-H3-CI-FB-D0-Original-Route-Pair-U5OriginalWeightedPairBlockHeadConsumesTheSameNativeFilteredJacobianAndRealGridDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
      "commit": "60aab27f0efa160b7c2892461c52a73417208e9e",
      "raw_archive_bytes": 94620,
      "raw_archive_sha256": "84adf1da24660cb270eca266fda10aedc8643cfc505df1050b56683074d5f8c0",
      "text_bytes": 126161,
      "text_sha256": "85b39aeb41dff6140bc4897fa2b5555fa16206162f2740b04239a2971cef8a28",
      "raw_olean_bytes": 311304,
      "raw_olean_sha256": "877d16a7149e275dca0a3faa6933be00595fc1a303e0931688e3a36d427dab47"
    },
    {
      "module": "U5ThePairedVirtualCoordinateCoverHasRankOnItsSpecifiedActualMarkCoordinatesDec29",
      "path": "Returns/161938019920-H3-CI-FB-D0-Original-Route-Pair-U5ThePairedVirtualCoordinateCoverHasRankOnItsSpecifiedActualMarkCoordinatesDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
      "commit": "60aab27f0efa160b7c2892461c52a73417208e9e",
      "raw_archive_bytes": 91456,
      "raw_archive_sha256": "afd99dde0d4146a02ae0d1bd32f46408351174f364b562d79ec51ee4acd3ca5a",
      "text_bytes": 121945,
      "text_sha256": "e37e81773e09b3a373bb5e936b11abf9a03b6936facd6662c8aa183a75addfc5",
      "raw_olean_bytes": 302632,
      "raw_olean_sha256": "6ead25b5e64110c8f840f7038a94a2a9259f135d0149c4f7e436d04e3e8a21e5"
    },
    {
      "module": "U5V24OriginalPairedThreeByThreeCellsAndOrdinaryDisjointPrefixesFillTheSameReceiverRectangleDec29",
      "path": "Returns/161938019920-H3-CI-FB-D0-Original-Route-Pair-U5V24OriginalPairedThreeByThreeCellsAndOrdinaryDisjointPrefixesFillTheSameReceiverRectangleDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
      "commit": "60aab27f0efa160b7c2892461c52a73417208e9e",
      "raw_archive_bytes": 144716,
      "raw_archive_sha256": "89c319014ac009f885593fadd289f4c1a5d097bd5a728a26f0d8fb6898f42718",
      "text_bytes": 192957,
      "text_sha256": "3800348fe122e00958ebb8a5fc67a115e8cd0e6f48776e6728b4440cd35bb424",
      "raw_olean_bytes": 505104,
      "raw_olean_sha256": "e01ddc1f2dbfe2ed1725cc36d0f75b2365308bb779e2a0f4cf2c9bf4965e5e61"
    },
    {
      "module": "U5V24TheFourOriginalPairedSliceColumnsHaveTheExactSameMarkTauLimitDec29",
      "path": "Returns/161938019920-H3-CI-FB-D0-Original-Route-Pair-U5V24TheFourOriginalPairedSliceColumnsHaveTheExactSameMarkTauLimitDec29-Strict-Type-Independent-K-Dec29R2.tar.xz.b64.txt",
      "commit": "60aab27f0efa160b7c2892461c52a73417208e9e",
      "raw_archive_bytes": 70092,
      "raw_archive_sha256": "7a24ff07660e53ad9db5ac0eade1d11740ce74719148454fbf61c93467d12d98",
      "text_bytes": 93457,
      "text_sha256": "751530cfed471c6d2b1c48d9149e136bed35075470acf9b646c6b36247047d98",
      "raw_olean_bytes": 241976,
      "raw_olean_sha256": "fdc2538b374b46d9e92cb19253a1cc4d4a0dbc63a799295e62e951d8990fe2d3"
    }
  ]
}
PIN_EOF
python3 - <<'PY_EXTRA' | tee exact-new-source-overlay-and-accepted-eight.log
import os,hashlib,pathlib,base64,json,subprocess,tarfile
m=json.load(open('exact-r3-overlay-and-accepted-pins.json')); inp=pathlib.Path('input')
def H(b):return hashlib.sha256(b).hexdigest()
def fetch(x,name):
 commit=os.environ['CAPSULE_COMMIT'] if x['commit']=='SAME_AS_VERIFIED_CAPSULE_COMMIT' else x['commit']
 assert len(commit)==40 and all(c in '0123456789abcdef' for c in commit)
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+commit+'/'+os.environ['DROOT']+'/'+x['path']
 p=pathlib.Path(name+'.b64.txt')
 subprocess.run(['curl','--proto','=https','--tlsv1.2','-fsSL','--max-time','90',url,'-o',str(p)],check=True)
 b=p.read_bytes();assert len(b)==x['text_bytes'] and H(b)==x['text_sha256'],x['path']
 d=base64.b64decode(b.strip(),validate=True);assert len(d)==x['raw_archive_bytes'] and H(d)==x['raw_archive_sha256'],name
 raw=pathlib.Path(name+'.tar.xz');raw.write_bytes(d)
 dest=pathlib.Path(name+'.members');dest.mkdir()
 with tarfile.open(raw) as z:
  for x0 in z:
   q=pathlib.PurePosixPath(x0.name);assert not q.is_absolute() and '..' not in q.parts and (x0.isfile() or x0.isdir()),q
  z.extractall(dest,filter='data')
 return dest
d=fetch(m['overlay'],'exact-r3-new-source-overlay')
subprocess.run(['sha256sum','-c','SHA256SUMS'],cwd=d,check=True)
plan=json.load(open(d/'new-stage-plan.json'));assert len(plan)==21 and len({x['module'] for x in plan})==21
accepted=set()
for x in m['already_accepted_load_only']:
 n=x['module']; assert n not in accepted and n not in {q['module'] for q in plan}
 z=fetch(x,'already-accepted-'+n)
 subprocess.run(['sha256sum','-c',n+'.SHA256SUMS'],cwd=z,check=True)
 o=z/(n+'.olean');raw=o.read_bytes()
 assert len(raw)==x['raw_olean_bytes'] and H(raw)==x['raw_olean_sha256']
 s=(z/(n+'.acceptance.log')).read_text()
 assert 'FB_D0_ACTUAL_STRICT_EXACT_TYPES_STD3_INDEPENDENT_KERNEL_ACCEPTED' in s and H(raw) in s
 for phase in ['strict','type-axioms','kernel']:assert 'exit=0' in (z/(n+'.'+phase+'.metrics')).read_text()
 assert 'replaying '+n in (z/(n+'.kernel.log')).read_text()
 p=inp/'parents'/(n+'.olean');assert not p.exists();p.write_bytes(raw)
 accepted.add(n)
 print('actual already accepted loaded only',n,H(raw))
assert len(accepted)==8
for p in (d/'new-source').glob('*.lean'):(inp/'new-source'/p.name).write_bytes(p.read_bytes())
(inp/'new-stage-plan.json').write_bytes((d/'new-stage-plan.json').read_bytes())
(inp/'already-accepted-r3-seed.json').write_text(json.dumps(sorted(accepted))+'\n')
print('new source targets',len(plan),'actual existing loaded only',len(accepted))
PY_EXTRA
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c - | tee runtime-check.log
timeout 120 tar --zstd -xf lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
lean --version | tee lean.version
grep -F "version $LVER," lean.version
(cd "$W/lean-$LVER-linux/lib/lean"; printf '%s  %s\n' 9ed3667be31b6ce04b831418a8bc9e99c44804b8ddaf52f6ebbdebfd26d8409e Init.olean c94f010d3e1d6d4e6dc45c23fd61b0ad1e6e16b9f3e122233831303fdf9e553b Init/Data/Nat/Div/Lemmas.olean | sha256sum -c -) | tee standard-runtime-check.log
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
test "$(git -C mathlib rev-parse HEAD^{tree})" = f18edc0401eb2459e5241329743eb8626fdff148
mapfile -t front < <(python3 -c 'import json; print("\n".join(x for x in json.load(open("input/actual-verified-original-router-physical-closure.json"))["actual_standard_roots"] if x.startswith("Mathlib.")))')
(cd mathlib
 printf '%s\n' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain' | sha256sum -c -
 timeout 360 lake exe cache get "${front[@]}"
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH); test -n "$LP"
export LEAN_PATH="$W/input/new-source:$W/input/parents:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_KERNEL_PATH="$LEAN_PATH"
export W
python3 - <<'PY' | tee exact-standard-router-facet-check.log
import os,pathlib,hashlib,json
w=pathlib.Path(os.environ['W']);inp=w/'input'
m=json.load(open(inp/'actual-verified-original-router-physical-closure.json'))
assert len(m['raw'])==34 and len(m['actual_header_imports'])==34
for x in m['raw']:
 p=inp/'parents'/(x['module']+'.olean')
 assert p.stat().st_size==x['raw_bytes'] and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==x['raw_sha256'],x['module']
 print('actual exact original parent',x['module'],x['raw_sha256'])
lines=(inp/'exact-standard-router-proof-facets.tsv').read_text().splitlines();assert len(lines)==6210 and len({x.split('\t')[2] for x in lines})==6210
paths=[pathlib.Path(x) for x in os.environ['LEAN_PATH'].split(':')]
for line in lines:
 h,n,rel=line.split('\t');p=next((q/rel for q in paths if (q/rel).is_file()),None)
 assert p and p.stat().st_size==int(n) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,rel
print('actual exact original standard proof facets',len(lines))
PY
# Each target has independent acceptance. No dependent target sees a failed output.
python3 - <<'PY'
import os,pathlib,hashlib,json,re,subprocess,tarfile,base64,sys
w=pathlib.Path(os.environ['W']);inp=w/'input';src=inp/'new-source'
def H(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def run(phase,mod,cmd,timeout=180):
 log=src/(mod+'.'+phase+'.log'); metrics=src/(mod+'.'+phase+'.metrics')
 with log.open('wb') as f:
  p=subprocess.run(['/usr/bin/time','-f',phase+'_s=%e peak_rss_kib=%M exit=%x','-o',str(metrics),'timeout',str(timeout),*cmd],cwd=src,stdout=f,stderr=subprocess.STDOUT)
 if p.returncode:
  print('ACTUAL_STAGE_'+phase.upper()+'_FAILED',mod,p.returncode,flush=True)
  if metrics.exists():print(metrics.read_text().strip(),flush=True)
  print('\n'.join(log.read_text(errors='replace').splitlines()[:100]+log.read_text(errors='replace').splitlines()[-100:]),flush=True)
  return False
 text=log.read_text(errors='replace')
 if re.search(r'(^|\s)(error:|warning:|PANIC|sorryAx)',text,re.M):
  print('ACTUAL_STAGE_OUTPUT_DIAGNOSTIC',mod,phase,text[-5000:],flush=True);return False
 return True
def emit(p):
 n=p.stat().st_size;h=H(p)
 if n<=1048576:
  print('H3_ARTIFACT_BEGIN',p.name,n,h,flush=True)
  b=base64.b64encode(p.read_bytes()).decode()
  for i in range(0,len(b),3000):print('H3_ARTIFACT_CHUNK '+b[i:i+3000])
  print('H3_ARTIFACT_END',h,flush=True)
 else:
  d=p.read_bytes();parts=[]
  for i in range(0,len(d),600000):
   q=p.with_name(p.name+f'.part{i//600000:03d}');q.write_bytes(d[i:i+600000]);parts.append(q)
  print('H3_ARTIFACT_AGGREGATE_BEGIN',p.name,n,h,len(parts),flush=True)
  for q in parts:emit(q)
  print('H3_ARTIFACT_AGGREGATE_END',p.name,n,h,len(parts),flush=True)
plan=json.load(open(inp/'new-stage-plan.json')); seeded=set(json.load(open(inp/'already-accepted-r3-seed.json'))); accepted=set(seeded)
for x in plan:
 mod=x['module']; a=src/('Audit'+mod+'.lean');p=src/(mod+'.lean');o=src/(mod+'.olean')
 assert H(p)==x['source_sha256'] and H(a)==x['audit_sha256']
 if not set(x['requires_prior_new_K'])<=accepted:print('SKIP_DEPENDENT_NO_ACTUAL_K',mod,flush=True);continue
 flags=['lean','-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
 if not run('strict',mod,flags+['-o',o.name,p.name],timeout=x['strict_timeout_s']):continue
 if not run('type-axioms',mod,flags+[a.name]):o.unlink(missing_ok=True);continue
 s=(src/(mod+'.type-axioms.log')).read_text();expected=set(x['expected_named_axiom_outputs'])
 named=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
 if len(named)!=len(expected) or {n for n,_ in named}!=expected or any(set(v.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'} for _,v in named):
  print('ACTUAL_STAGE_TYPE_AXIOM_MISMATCH',mod,named,sorted(expected),flush=True);o.unlink(missing_ok=True);continue
 (src/(mod+'.type-axioms.json')).write_text(json.dumps({'verified_named_std3':named},indent=2)+'\n')
 if not run('kernel',mod,['leanchecker','-v',mod]):o.unlink(missing_ok=True);continue
 if 'replaying '+mod not in (src/(mod+'.kernel.log')).read_text():print('ACTUAL_KERNEL_REPLAY_MARKER_MISSING',mod,flush=True);o.unlink(missing_ok=True);continue
 accepted.add(mod)
 receipt=src/(mod+'.acceptance.log');receipt.write_text(f'FB_D0_ACTUAL_STRICT_EXACT_TYPES_STD3_INDEPENDENT_KERNEL_ACCEPTED module={mod} exact_types={len(expected)} raw_sha256={H(o)} no_whole_scope_claim\n')
 print(receipt.read_text().strip(),flush=True)
 for phase in ['strict','type-axioms','kernel']:print((src/(mod+'.'+phase+'.metrics')).read_text().strip(),flush=True)
 include=[p,a,o,*[src/(mod+'.'+phase+'.'+suf) for phase in ['strict','type-axioms','kernel'] for suf in ['log','metrics']],src/(mod+'.type-axioms.json'),receipt,inp/'actual-verified-original-router-physical-closure.json',inp/'exact-standard-router-facet-provenance.json',inp/'new-stage-plan.json',w/'fixed-pins.log',w/'exact-r3-overlay-and-accepted-pins.json',w/'exact-new-source-overlay-and-accepted-eight.log',w/'exact-old-data-transport.log',w/'runtime-check.log',w/'standard-runtime-check.log',w/'exact-standard-router-facet-check.log',w/'lean.version']
 sums=w/(mod+'.SHA256SUMS');assert len({p.name for p in include})==len(include)
 sums.write_text(''.join(H(p)+'  '+p.name+'\n' for p in include))
 archive=w/('H3-CI-FB-D0-Original-Route-Pair-'+mod+'-Strict-Type-Independent-K-Dec29R3.tar.xz')
 with tarfile.open(archive,'w:xz') as z:
  for p in include+[sums]:z.add(p,arcname=p.name,recursive=False)
 emit(archive)
print('ACTUAL_NEW_FB_D0_ROUTE_PAIR_K_TOTAL',len(accepted-seeded),len(plan),flush=True)
if len(accepted-seeded)!=len(plan):sys.exit(1)
PY
