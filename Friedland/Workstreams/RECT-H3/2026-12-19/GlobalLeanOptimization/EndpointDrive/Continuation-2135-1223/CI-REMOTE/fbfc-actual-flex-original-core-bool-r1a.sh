#!/usr/bin/env bash
# Actual original Flex40 Core/Reserve/cap38 definitions only, exact input raw.
# Consume the independently K-accepted same-owner interval/Bool proof.
# No original geometry reconstruction; later exact Flex40.grid hookup.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-actual-flex-original-core-bool-r1a'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=ActualOriginalFlex40CoreIffCompleteVariableIntervalCheckerDec28R5
GEN=SelectActualOriginalExternalFlex40CoreReserveAndCap38Dec28R2
SEL=FBFCActualExternalFlex40CoreReserveCapSelectedDec28
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=Rotate_Floor_Div_List_Basic_Ring lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -k "$W"
awk '/^MemAvailable:/{seen=1; if($2<4450000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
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

cat > exact-flex-core-parent-and-donor-pins.json <<'PINS_EOF'
[
  {
    "commit": "0c33aef1e267dcdbb2c4a8e42056fcdd0ce8dff3",
    "file": "161575874313-H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "sha": "a2551e80dfe3f7a9821dd2fe445564a1a7f0fd6878ea0e99c6e611d3487f5583",
    "members": 17,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "exact_types=12; kernel=independent;",
    "raw": {
      "FBFCExactNativeCyclicFlowMinPrefixDec28R2.olean": "41b9ba275c1b83c0f6aa5eb75bcd9ff71e1ad7aacd9179e0449709a8b57a9b6e"
    }
  },
  {
    "commit": "cf85a1e5fbc17e32ff09e33c588904e26dbb741e",
    "file": "161582274360-H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "sha": "46183ca84f2b21f4f50a03cb8a29121b31627da0a5a1b68db7e7c538e4af42ce",
    "members": 20,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "exact_types=7; kernel=independent;",
    "raw": {
      "FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.olean": "f1e99f37cd9a03628f8f3a2d8e282c22ff18b062be6531582a18779e87135326"
    }
  },
  {
    "commit": "6afe3ee5dd5f3b14d7ec612ec55bad4006eb778d",
    "file": "161612224266-H3-FBFC-Actual-Original-Core-Canonical-Numerical-Complete-Physical-Pay-Room-On-Previously-Accepted-Exact-Selected-Dec28R5.tar.xz.b64.txt",
    "sha": "20b3d6838d7c29bb740c0e5b9ced1c93339154ba6c1eb2aaa2edc5ad36c6b71e",
    "members": 26,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_actual_original_core_numerical_iff=accepted;",
    "raw": {
      "FBFCActualOriginalCoreDefinitionsSelectedDec28.olean": "7c1c02e8da4748c1803555890809ee0c61cb5177163fcdbee1a84cf11053af6f"
    }
  },
  {
    "commit": "cf2fb3a8035c304a28f6356bd8039fe61acd27dd",
    "file": "161622206302-H3-FBFC-Actual-Original-Canonical-All-Owner-Packet-Plans-Without-Extra-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "sha": "35acc456514401e477c3900e0bc47375f14af28e59847bea9dfd74ad68faa6cb",
    "members": 23,
    "sums": "SHA256SUMS",
    "accept": "acceptance.log",
    "marker": "CI_FBFC_actual_width_free_original_canonical_same_all_owner_packets=accepted;",
    "raw": {
      "complete-2601-proof-facets-pins.tsv": "29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c"
    }
  },
  {
    "commit": "3acb1cf9b84c00711bb64a8900e8ca3342fdef87",
    "file": "161702568550-H3-FBFC-Exact-All-Owner-Flex-Signed-Cyclic-Intervals-Single-Start-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "0d8772bfac75da443d877c0d2c1e16b15bdc6a1f7b4cc3693fa7c95dfe4ddc1a",
    "members": 15,
    "sums": "H3CompleteOriginalFlexCycleIntervalDec28R4.SHA256SUMS",
    "accept": "H3CompleteOriginalFlexCycleIntervalDec28R4.acceptance.log",
    "marker": "FBFC_FLEX_SIGNED_ALL_OWNER_INTERVAL_CYCLE_IFF=accepted;",
    "raw": {
      "H3CompleteOriginalFlexCycleIntervalDec28R4.olean": "7cfa29b530ba759ce94e2acb6e1645af956586b70a52c7d0ede839266a146730"
    }
  },
  {
    "commit": "f6cb5d5f172364eb619f4b781583eae2aefcc91e",
    "file": "161702568550-H3-FBFC-Exact-All-Owner-Flex-One-State-Linear-Checker-Complete-Pure-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "722701941d8fcb10c752e52e4263acef15c2c010d088b85665e9d0b6f47bc731",
    "members": 15,
    "sums": "H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.SHA256SUMS",
    "accept": "H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.acceptance.log",
    "marker": "FBFC_FLEX_SINGLE_STATE_LINEAR_CHECKER_IFF=accepted;",
    "raw": {
      "H3CompleteOriginalFlexCycleIntervalLinearCheckerDec28R3.olean": "5ee09f4256f599897d7c22fdc41290819336ba13c20d0174dfb1082edd4df420"
    }
  },
  {
    "commit": "7db20065ab51e36e8a5797e48a93a0d9b954c41d",
    "file": "161721336712-H3-FBFC-True-Original-Fin-Flex-Same-Owner-Variable-Incoming-Stock-Iff-Signed-Cycle-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "8beb2a0c901001424bdc843e6ec9ad17a94246147c0d3339b77cbed9e5d87331",
    "members": 20,
    "sums": "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.SHA256SUMS",
    "accept": "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.acceptance.log",
    "marker": "FBFC_ORIGINAL_FIN_SAME_OWNER_VARIABLE_INCOMING_STOCK_IFF_SIGNED_CYCLE=accepted;",
    "raw": {
      "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.olean": "c082ffd4d167ea9862904df22c1d94f815ab9441001db112475e487938e44ad6"
    },
    "source": {
      "FBFCPhysicalFinIntervalCycleIsTheOriginalVariableIncomingBudgetDec28R4.lean": "39b309d5ba2fda4cd51db74b8ebe671a7f5c2703074394ccd4929c881ade2b78"
    }
  },
  {
    "commit": "e55e0e3f27e8fe39f7faa1e2df77e8b5aac92bb5",
    "file": "161721336712-H3-FBFC-True-Original-Fin-Flex-Same-Owner-Variable-Incoming-Stock-Iff-One-Pass-Bool-Strict-Type-Independent-K-Dec28R2.tar.xz.b64.txt",
    "sha": "b254c423a364c5e036e3f691d683038aecd12b5c2844611f2870e2918c01290e",
    "members": 20,
    "sums": "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.SHA256SUMS",
    "accept": "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.acceptance.log",
    "marker": "FBFC_ORIGINAL_FIN_SAME_OWNER_VARIABLE_INCOMING_STOCK_IFF_ONE_PASS_BOOL=accepted;",
    "raw": {
      "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.olean": "1ed1b9720a354c32608b4bb0027c023070446d762f974abc2f737908c5361ef3"
    },
    "source": {
      "FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2.lean": "0a3935aff3848eede6417c5cd5efdf0b5d2d416029643a9017c06575f8fd9bb3"
    }
  },
  {
    "commit": "42f7e87b6ac71d964bee959715781f5cfbdecd5d",
    "sha": "b1421266fb27c9311082d0890644c40a3602bf015dcdaecc39c50f94bfc56e16",
    "members": 3,
    "sums": "SHA256SUMS",
    "raw": {
      "Flex40.olean": "c02239b5c17e2212711fc218056039ff592293f481e20d569dec7a23a1a37c62"
    },
    "donor": true,
    "source_sha": "7e5f94b9ef416c528fc5866ed9e276f7ca8c37cc0d9185ed5b56e410797edcda",
    "parts": [
      {
        "file": "H3-FBFC-Actual-Original-Flex40-Exact-Raw-And-Source-Donor-Only-Dec28.tar.xz.part000.b64.txt",
        "bytes": 280000,
        "sha": "4a6a3795ffb4f795df0d9a3aff0b874545d64c8d2487059d941a0ba8c4d29621"
      },
      {
        "file": "H3-FBFC-Actual-Original-Flex40-Exact-Raw-And-Source-Donor-Only-Dec28.tar.xz.part001.b64.txt",
        "bytes": 280000,
        "sha": "fcf0895f65a78c94181fec429746665d986a464c710c4477e4df6d036f6651f6"
      },
      {
        "file": "H3-FBFC-Actual-Original-Flex40-Exact-Raw-And-Source-Donor-Only-Dec28.tar.xz.part002.b64.txt",
        "bytes": 31852,
        "sha": "2666045ae514bf1031f0368926cd7414bba910c3eb2598e12c282a81466c18fb"
      }
    ]
  }
]
PINS_EOF
mkdir donors
python3 - <<'FETCH'|tee all-native-flex-original-parent-raw-check.log
import urllib.request,hashlib,tarfile,io,base64,json,pathlib,re
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('exact-flex-core-parent-and-donor-pins.json')):
 assert re.fullmatch(r'[0-9a-f]{40}',p['commit']) and isinstance(p['members'],int)
 root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
 def get(f):
  with urllib.request.urlopen(urllib.request.Request(root+f,headers={'User-Agent':'H3 exact accepted originals and selected Flex definition raw'}),timeout=80) as r:
   assert r.status==200;q=r.read(2400000);assert len(q)<2400000
  return base64.b64decode(b''.join(q.split()),validate=True)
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
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Ring
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP"
export H3_PINNED_FLEX_LITE_LEAN_PATH="$W:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_FLEX_LITE_LEAN_PATH"
python3 - <<'FCT'|tee mathlib-raw-facet-check.log
import hashlib,pathlib,os
rows=pathlib.Path('complete-2601-proof-facets-pins.tsv').read_text().splitlines();assert len(rows)==2601 and len({x.split('\t')[2]for x in rows})==2601
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_FLEX_LITE_LEAN_PATH'].split(':')];total=0
for row in rows:
 h,size,n=row.split('\t');p=next((q/n for q in paths if (q/n).is_file()),None)
 assert p and p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
 total+=int(size)
assert total==569045864
print('actual exact 2601 proof facets',total)
FCT
cat > audit-standard-named.py <<'AUDIT_STD'
import re,sys,json,pathlib
f=pathlib.Path(sys.argv[1]);s=f.read_text();expected=set(sys.argv[2:])
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
assert len(rows)==len(expected) and set(n for n,_ in rows)==expected,rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows)
assert 'sorryAx' not in s and 'error:' not in s
f.with_suffix('.json').write_text(json.dumps(dict(verified_named_std3=rows),indent=2)+'\n')
AUDIT_STD


cat > "$GEN.lean" <<'GEN_EOF'
import Lean.Replay
import Lean.Util.FoldConsts
open Lean

/- The input declarations are read from exact original raw module bytes.
   No research environment is imported; the destination starts from pinned
   standard Mathlib parents. Only the actual required arithmetic declaration
   closure is newly added, with explicit doCheck=true. -/
namespace H3ExactFlexCoreSelection
def stop {α:Type} (s:String) : IO α := throw <| IO.userError s
def same (a b:ConstantInfo):Bool :=
  a.name==b.name && a.type==b.type && a.levelParams==b.levelParams &&
  a.value? (allowOpaque:=true)==b.value? (allowOpaque:=true)
def asDecl (ci:ConstantInfo):Option Declaration :=
  match ci with
  | .defnInfo x => some (.defnDecl x)
  | .thmInfo x => some (.thmDecl x)
  | .opaqueInfo x => some (.opaqueDecl x)
  | _ => none
end H3ExactFlexCoreSelection
open H3ExactFlexCoreSelection

unsafe def main (args:List String):IO Unit := do
  let [providers,out,file]:=args | stop "providers outModule outputFile"
  initSearchPath (←findSysroot)
  let some lp←IO.getEnv "H3_PINNED_FLEX_LITE_LEAN_PATH" | stop "missing pinned actual selected core+standard path"
  Lean.searchPathRef.set ((lp.splitOn ":").map System.FilePath.mk)
  let imports:Array Import := #[{module:=`FBFCActualOriginalCoreDefinitionsSelectedDec28}]
  let orig←importModules imports {} 0 (loadExts:=false)
  let mut donor:Std.HashMap Name (String×ConstantInfo):={}
  let mut keep:Array CompactedRegion:=#[]
  let mut conflicts:NameSet:={}
  for f in (←IO.FS.readFile providers).splitOn "\n" do
    if f.isEmpty then continue
    let (md,reg)←readModuleData ⟨f⟩
    keep:=keep.push reg
    IO.println s!"ORIGINAL_RAW_PROVIDER {f} {md.constants.size}"
    for ci in md.constants do
      if let some (_,old):=donor[ci.name]? then
        unless same old ci do conflicts:=conflicts.insert ci.name
      else donor:=donor.insert ci.name (f,ci)
  let roots:List Name := [
    `RectangularH3.Backwards107.YearEnd.Flex40.Core,
    `RectangularH3.Backwards107.YearEnd.Flex40.Reserve,
    `RectangularH3.Backwards107.YearEnd.Flex40.cap38]
  let mut todo:=roots
  let mut seen:NameSet:={}
  let mut add:Std.HashMap Name ConstantInfo:={}
  let mut missing:List Name:=[]
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if seen.contains n then continue
    seen:=seen.insert n
    if let some ci:=orig.find? n then
      if let some (_,old):=donor[n]? then
        unless same ci old do stop s!"STANDARD_ORIGINAL_MISMATCH {n}"
      continue
    let some (f,ci):=donor[n]? |
      missing:=n::missing
      IO.println s!"UNRESOLVED_ORIGINAL_CONSTANT {n}"
      continue
    if conflicts.contains n then stop s!"AMBIGUOUS_ORIGINAL_CONSTANT {n}"
    if ci.isUnsafe || ci.isPartial then stop s!"UNSAFE_OR_PARTIAL {n}"
    unless (asDecl ci).isSome do stop s!"NON_DEF_THM_OR_OPAQUE {n}"
    let used:=ci.getUsedConstantsAsSet.toList
    if used.any (fun k=>k==`sorryAx) then stop s!"SORRY_DEPENDENCY {n}"
    add:=add.insert n ci
    IO.println s!"SELECTED_ORIGINAL {n} FROM {f} DEPS {used.length}"
    todo:=used++todo
  unless missing.isEmpty do stop s!"MISSING_EXACT_ORIGINAL_DEPS {missing.length}"
  let mut env:=orig.setMainModule out.toName
  let mut pending:=add.toList
  let mut checked:Array ConstantInfo:=#[]
  while !pending.isEmpty do
    let mut next:List (Name×ConstantInfo):=[]
    let mut progress:=false
    for (n,ci) in pending do
      if ci.getUsedConstantsAsSet.toList.all (fun k=>(env.find? k).isSome) then
        let some decl:=asDecl ci | stop s!"unsupported {n}"
        match env.addDeclCore 0 0 decl none (doCheck:=true) with
        | .ok e => env:=e
        | .error ex =>
          let msg ← (ex.toMessageData {}).toString
          stop s!"KERNEL_REJECTED {n}: {msg}"
        let some got:=env.toKernelEnv.find? n | stop s!"not in real kernel env {n}"
        unless same got ci do stop s!"ORIGINAL_TYPE_BODY_OR_LEVELS_CHANGED {n}"
        checked:=checked.push got
        progress:=true
        IO.println s!"EXACT_TYPE_BODY_LEVELS_DOCHECK_TRUE {n}"
      else next:=(n,ci)::next
    unless progress do stop "DEPENDENCY_CYCLE_OR_MISSING_CHECKED_PARENT"
    pending:=next.reverse
  unless checked.size==add.size do stop "selected count mismatch"
  let md:ModuleData:={isModule:=false,imports:=imports,constNames:=checked.map (·.name),constants:=checked,extraConstNames:=#[],entries:=#[]}
  saveModuleData ⟨file⟩ out.toName md
  IO.println s!"EXACT_ACTUAL_EXTERNAL_FLEX_CORE_RESERVE_TERMS_DOCHECK_TRUE {checked.size}; original_inputs={keep.size}; no_additional_axioms"
GEN_EOF
printf '%s  %s\n' 2e12c38b5b1def126bc22cdff3301d1e4c2759c4567dfac927061bd94186d09b "$GEN.lean" | sha256sum -c -
cat > "AuditSelected.lean" <<'AS_EOF'
import FBFCActualExternalFlex40CoreReserveCapSelectedDec28
namespace RectangularH3.Backwards107.YearEnd
example (a b t:Nat)(g:Fin a):RectangularH3.Backwards107.YearEnd.Flex40.cap38 a b t g=
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b (RectangularH3.expected a b (RectangularH3.L a b+t))
 let P:=(finRotate a).symm
 max (d (P (P g))) (d (P (P (P g)))):=rfl

example (a b t:Nat)(A B:Fin a→Nat):RectangularH3.Backwards107.YearEnd.Flex40.Reserve a b t A B↔
 let c:=RectangularH3.L a b+t
 let r:=RectangularH3.expected a b c
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let P:=(finRotate a).symm
 ∀ g,let e:=c-b-d (P g)
     let W:=(b-M g)*e
     let D:=A (P (P g))+B (P (P (P g)))
     W≤r-b-d (P g)+D ∧
     D+M (P (P g))+M (P (P (P g)))+(e-1)*RectangularH3.Backwards107.YearEnd.Flex40.cap38 a b t g≤W :=
 Iff.rfl

example (a b t:Nat):RectangularH3.Backwards107.YearEnd.Flex40.Core a b t↔
 let c:=RectangularH3.L a b+t
 let r:=RectangularH3.expected a b c
 let m:=r/a
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let P:=(finRotate a).symm
 b≤2*m ∧ m+1≤b ∧
 (∃ A B:Fin a→Nat,(∀i,A i+B i=RectangularH3.PaperPencil.nativeSupplyU6 a b r i)∧
    RectangularH3.Backwards107.YearEnd.Flex40.Reserve a b t A B)∧
 ∀g,(0<d g∧3*d g+2≤M g)∧1≤c-b-d (P g):=
 Iff.rfl
#print axioms RectangularH3.Backwards107.YearEnd.Flex40.Core
#print axioms RectangularH3.Backwards107.YearEnd.Flex40.Reserve
#print axioms RectangularH3.Backwards107.YearEnd.Flex40.cap38
end RectangularH3.Backwards107.YearEnd
AS_EOF
printf '%s  %s\n' 46ed8b4571077bc7586acba186c4245f91c5e0c4e0de2407416dbe23a73955c2 "AuditSelected.lean" | sha256sum -c -
cat > "$M.lean" <<'SRC_EOF'
import FBFCPhysicalFinVariableIncomingBudgetOnePassBoolIffDec28R2
import FBFCActualExternalFlex40CoreReserveCapSelectedDec28
open RectangularH3 RectangularH3.Backwards107
open H3CompleteOriginalFlexCycleIntervalDec28
open RectangularH3.Backwards107.YearEnd.FBFCPhysicalFinIntervalCycleDec28

namespace RectangularH3.Backwards107.YearEnd
noncomputable section

/-- The same native sender i and receiver N²i from original Flex40, never
    newly chosen or independently permuted across the physical construction. -/
def actualFlexSupplyDec28 (a b t:ℕ)(i:Fin a):ℕ:=
 RectangularH3.PaperPencil.nativeSupplyU6 a b (expected a b (L a b+t)) i

def actualFlexReceiverWeightDec28 (a b t:ℕ)(i:Fin a):ℕ:=
 let c:=L a b+t
 let r:=expected a b c
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let N:=finRotate a
 (b-M (N (N i)))*(c-b-d (N i))

def actualFlexReceiverCellDec28 (a b t:ℕ)(i:Fin a):ℕ:=
 let r:=expected a b (L a b+t)
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let N:=finRotate a
 r-b-d (N i)

def actualFlexReceiverCostDec28 (a b t:ℕ)(i:Fin a):ℕ:=
 let c:=L a b+t
 let r:=expected a b c
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let N:=finRotate a
 let P:=N.symm
 M i+M (P i)+(c-b-d (N i)-1)*max (d i) (d (P i))

theorem actual_Flex40_reserve_iff_same_sender_variable_receiver_interval_dec28
 (a b t:ℕ)(A B:Fin a→ℕ):
 RectangularH3.Backwards107.YearEnd.Flex40.Reserve a b t A B ↔
 ∀i, actualFlexReceiverWeightDec28 a b t i≤
        actualFlexReceiverCellDec28 a b t i+(A i+B ((finRotate a).symm i)) ∧
      (A i+B ((finRotate a).symm i))+actualFlexReceiverCostDec28 a b t i≤
        actualFlexReceiverWeightDec28 a b t i := by
 unfold RectangularH3.Backwards107.YearEnd.Flex40.Reserve
 dsimp only
 constructor
 · intro old i
   have h:=old (finRotate a (finRotate a i))
   unfold RectangularH3.Backwards107.YearEnd.Flex40.cap38 at h
   dsimp only at h
   simp only [Equiv.symm_apply_apply] at h
   simp only [actualFlexReceiverWeightDec28,actualFlexReceiverCellDec28,
     actualFlexReceiverCostDec28]
   exact ⟨h.1,by simpa only [Nat.add_assoc] using h.2⟩
 · intro new g
   have h:=new ((finRotate a).symm ((finRotate a).symm g))
   simp only [actualFlexReceiverWeightDec28,actualFlexReceiverCellDec28,
     actualFlexReceiverCostDec28,Equiv.apply_symm_apply] at h
   unfold RectangularH3.Backwards107.YearEnd.Flex40.cap38
   dsimp only
   exact ⟨h.1,by simpa only [Nat.add_assoc] using h.2⟩

/-- Unlike old FlexGrid40.fromWord, no bound on bits per transfer or owner
    count is imposed; the exact original Flex40 geometric hypotheses remain. -/
def ActualFlex40CompleteIntervalReadyDec28 (a b t:ℕ):Prop:=
 let c:=L a b+t
 let r:=expected a b c
 let m:=r/a
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 4≤a∧1≤b∧u5OriginalRealTwoPacketSeatsDec26 a b t∧
 b≤2*m∧m+1≤b∧
 checkCycle (extend (actualFlexSupplyDec28 a b t))
  (diffLo (actualFlexSupplyDec28 a b t) (actualFlexReceiverWeightDec28 a b t) (actualFlexReceiverCostDec28 a b t))
  (diffHi (actualFlexSupplyDec28 a b t) (actualFlexReceiverWeightDec28 a b t) (actualFlexReceiverCellDec28 a b t)) a=true ∧
 ∀g,(0<d g∧3*d g+2≤M g)∧1≤c-b-d ((finRotate a).symm g)

theorem actual_Flex40_complete_interval_ready_iff_the_exact_original_geometry_dec28
 (a b t:ℕ):
 ActualFlex40CompleteIntervalReadyDec28 a b t ↔
 4≤a∧1≤b∧u5OriginalRealTwoPacketSeatsDec26 a b t∧RectangularH3.Backwards107.YearEnd.Flex40.Core a b t := by
 unfold ActualFlex40CompleteIntervalReadyDec28 RectangularH3.Backwards107.YearEnd.Flex40.Core
 dsimp only
 constructor
 · rintro ⟨ha,hb,seat,mlo,mhi,hcheck,pay⟩
   have hf:= (actual_variable_incoming_budget_iff_one_pass_bool
     (by omega:0<a) (actualFlexSupplyDec28 a b t) (actualFlexReceiverWeightDec28 a b t)
     (actualFlexReceiverCellDec28 a b t) (actualFlexReceiverCostDec28 a b t)).mpr hcheck
   obtain ⟨A,B,stock,budget⟩:=hf
   exact ⟨ha,hb,seat,mlo,mhi,⟨A,B,stock,
     (actual_Flex40_reserve_iff_same_sender_variable_receiver_interval_dec28 a b t A B).mpr budget⟩,pay⟩
 · rintro ⟨ha,hb,seat,mlo,mhi,⟨A,B,stock,budget⟩,pay⟩
   have hf:RealFlow (actualFlexSupplyDec28 a b t) (actualFlexReceiverWeightDec28 a b t)
     (actualFlexReceiverCellDec28 a b t) (actualFlexReceiverCostDec28 a b t):=
     ⟨A,B,stock,(actual_Flex40_reserve_iff_same_sender_variable_receiver_interval_dec28 a b t A B).mp budget⟩
   have hcheck:= (actual_variable_incoming_budget_iff_one_pass_bool
     (by omega:0<a) (actualFlexSupplyDec28 a b t) (actualFlexReceiverWeightDec28 a b t)
     (actualFlexReceiverCellDec28 a b t) (actualFlexReceiverCostDec28 a b t)).mp hf
   exact ⟨ha,hb,seat,mlo,mhi,hcheck,pay⟩

#print axioms actual_Flex40_reserve_iff_same_sender_variable_receiver_interval_dec28
#print axioms actual_Flex40_complete_interval_ready_iff_the_exact_original_geometry_dec28

/-- Logical Bool on the exact native kernel terms, not a claim of selected
    raw LCNF executability; the interval scan itself is executable pure Init. -/
noncomputable instance (a b t:Nat):Decidable (ActualFlex40CompleteIntervalReadyDec28 a b t):=by
 unfold ActualFlex40CompleteIntervalReadyDec28 u5OriginalRealTwoPacketSeatsDec26
 dsimp only
 infer_instance

noncomputable def actualFlex40CompleteIntervalBoolDec28 (a b t:Nat):Bool:=
 decide (ActualFlex40CompleteIntervalReadyDec28 a b t)

theorem actual_Flex40_complete_interval_bool_iff_the_exact_original_geometry_dec28
 (a b t:Nat):
 actualFlex40CompleteIntervalBoolDec28 a b t=true ↔
 4≤a∧1≤b∧u5OriginalRealTwoPacketSeatsDec26 a b t∧RectangularH3.Backwards107.YearEnd.Flex40.Core a b t:=by
 change decide (ActualFlex40CompleteIntervalReadyDec28 a b t)=true↔_
 exact decide_eq_true_iff.trans
   (actual_Flex40_complete_interval_ready_iff_the_exact_original_geometry_dec28 a b t)
#print axioms actual_Flex40_complete_interval_bool_iff_the_exact_original_geometry_dec28
end
end RectangularH3.Backwards107.YearEnd
SRC_EOF
printf '%s  %s\n' e161c49a5cf6481b5c7c992b66d7ef7d46cc7f4c410d2630fd64d925589c9313 "$M.lean" | sha256sum -c -
cat > "Audit.lean" <<'AUD_EOF'
import ActualOriginalFlex40CoreIffCompleteVariableIntervalCheckerDec28R5
namespace RectangularH3.Backwards107.YearEnd
example (a b t:Nat):actualFlex40CompleteIntervalBoolDec28 a b t=true ↔
 4≤a∧1≤b∧u5OriginalRealTwoPacketSeatsDec26 a b t∧RectangularH3.Backwards107.YearEnd.Flex40.Core a b t :=
 actual_Flex40_complete_interval_bool_iff_the_exact_original_geometry_dec28 a b t
example (a b t:Nat):ActualFlex40CompleteIntervalReadyDec28 a b t ↔
 4≤a∧1≤b∧u5OriginalRealTwoPacketSeatsDec26 a b t∧RectangularH3.Backwards107.YearEnd.Flex40.Core a b t :=
 actual_Flex40_complete_interval_ready_iff_the_exact_original_geometry_dec28 a b t
example (a b t:Nat)(A B:Fin a→Nat):
 RectangularH3.Backwards107.YearEnd.Flex40.Reserve a b t A B ↔
 ∀i,actualFlexReceiverWeightDec28 a b t i≤
      actualFlexReceiverCellDec28 a b t i+(A i+B ((finRotate a).symm i)) ∧
    (A i+B ((finRotate a).symm i))+actualFlexReceiverCostDec28 a b t i≤actualFlexReceiverWeightDec28 a b t i :=
 actual_Flex40_reserve_iff_same_sender_variable_receiver_interval_dec28 a b t A B
#print axioms actual_Flex40_complete_interval_bool_iff_the_exact_original_geometry_dec28
#print axioms actual_Flex40_complete_interval_ready_iff_the_exact_original_geometry_dec28
#print axioms actual_Flex40_reserve_iff_same_sender_variable_receiver_interval_dec28
end RectangularH3.Backwards107.YearEnd
AUD_EOF
printf '%s  %s\n' a7f143bd418b0b2df7d508b8145fff1a1268aaeb81cd1a39a884ec31d3ebda19 "Audit.lean" | sha256sum -c -

printf '%s\n' "$W/donors/Flex40.olean" > original-providers.txt
/usr/bin/time -f 'selector_strict_s=%e peak_rss_kib=%M exit=%x' -o selector-strict.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$GEN.olean" "$GEN.lean" 2>&1|tee selector-strict.log
/usr/bin/time -f 'original_flex_selected_docheck_s=%e peak_rss_kib=%M exit=%x' -o selector.metrics timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$GEN.lean" original-providers.txt "$SEL" "$SEL.olean" 2>&1|tee selector.log
grep -F "EXACT_ACTUAL_EXTERNAL_FLEX_CORE_RESERVE_TERMS_DOCHECK_TRUE" selector.log
/usr/bin/time -f 'exact_original_three_bodies_s=%e peak_rss_kib=%M exit=%x' -o selected-type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false AuditSelected.lean 2>&1|tee selected-type-axioms.log
python3 audit-standard-named.py selected-type-axioms.log RectangularH3.Backwards107.YearEnd.Flex40.Core RectangularH3.Backwards107.YearEnd.Flex40.Reserve RectangularH3.Backwards107.YearEnd.Flex40.cap38
/usr/bin/time -f 'selected_original_independent_K_s=%e peak_rss_kib=%M exit=%x' -o selected-kernel.metrics timeout 100 leanchecker -v "$SEL" 2>&1|tee selected-kernel.log
grep -Fx "replaying $SEL" selected-kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' selector-strict.log selector.log selected-type-axioms.log selected-kernel.log;then exit 5;fi
printf 'ACTUAL_ORIGINAL_FLEX40_CORE_RESERVE_CAP38_EXACT_BODIES_SELECTED=accepted; three original type/body audits; doCheck true; std3; independent_K; no old geometry proof re-elaborated\n'|tee selected-acceptance.log
sf=("$GEN.lean" "$SEL.olean" AuditSelected.lean selector-strict.metrics selector-strict.log selector.metrics selector.log selected-type.metrics selected-type-axioms.log selected-type-axioms.json selected-kernel.metrics selected-kernel.log selected-acceptance.log exact-flex-core-parent-and-donor-pins.json all-native-flex-original-parent-raw-check.log fixed-pins.log lean.version runtime-check.log standard-check.log complete-2601-proof-facets-pins.tsv mathlib-raw-facet-check.log)
sha256sum "${sf[@]}" > SelectedSHA256SUMS;sha256sum -c SelectedSHA256SUMS
A=H3-FBFC-Exact-Original-Flex40-Core-Reserve-Cap38-Selected-Original-Bodies-DoCheck-And-Independent-K-Dec28.tar.xz
tar -cJf "$A" -- "${sf[@]}" SelectedSHA256SUMS;emit_verified_return "$A" "$A"
/usr/bin/time -f 'actual_flex_core_bool_strict_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1|tee strict.log
/usr/bin/time -f 'actual_three_flex_core_types_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1|tee type-axioms.log
python3 audit-standard-named.py type-axioms.log RectangularH3.Backwards107.YearEnd.actual_Flex40_complete_interval_bool_iff_the_exact_original_geometry_dec28 RectangularH3.Backwards107.YearEnd.actual_Flex40_complete_interval_ready_iff_the_exact_original_geometry_dec28 RectangularH3.Backwards107.YearEnd.actual_Flex40_reserve_iff_same_sender_variable_receiver_interval_dec28
/usr/bin/time -f 'actual_flex_core_bool_K_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 100 leanchecker -v "$M" 2>&1|tee kernel.log
grep -Fx "replaying $M" kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log;then exit 5;fi
printf 'ACTUAL_FLEX40_ORIGINAL_CORE_AND_RESERVE_EQUIVALENT_TO_COMPLETE_LOGICAL_BOOL=accepted; exact_three_types_std3_independent_K; not selected-raw LCNF; original Grid consumption pending; no_cut\n'|tee acceptance.log
files=("$M.lean" "$M.olean" "$SEL.olean" Audit.lean strict.log type.metrics type-axioms.log type-axioms.json kernel.metrics kernel.log strict.metrics acceptance.log exact-flex-core-parent-and-donor-pins.json all-native-flex-original-parent-raw-check.log fixed-pins.log lean.version runtime-check.log standard-check.log complete-2601-proof-facets-pins.tsv mathlib-raw-facet-check.log)
sha256sum "${files[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
A=H3-FBFC-Actual-Original-Flex40-Complete-Same-Owner-Variable-Interval-Logical-Bool-Iff-Strict-Type-Independent-K-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS;emit_verified_return "$A" "$A"
