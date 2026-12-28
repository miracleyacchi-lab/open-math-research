#!/usr/bin/env bash
# Existing proven external TwoLite40 physical construction, exact original Core.
# Thin width-free arithmetic adapter consumes actual original R5 and packet
# theorem. No geometry reconstruction; later actual TwoLite40.grid hookup.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-existing-two-lite-core-adapter-r2-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=FBFCOriginalCoreToActualExternalTwoLite40CoreDec28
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

SEL=FBFCSelectedActualExternalTwoLite40CoreOnlyDec28
GEN=SelectExactActualExternalTwoLite40CoreOnlyDec28


cat > "$GEN.lean" <<'GEN_EOF'
import Lean.Replay
import Lean.Util.FoldConsts
open Lean

/- The input declarations are read from exact original raw module bytes.
   No research environment is imported; the destination starts from pinned
   standard Mathlib parents. Only the actual required arithmetic declaration
   closure is newly added, with explicit doCheck=true. -/
namespace H3ExactTwoLiteCoreSelection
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
end H3ExactTwoLiteCoreSelection
open H3ExactTwoLiteCoreSelection

unsafe def main (args:List String):IO Unit := do
  let [providers,out,file]:=args | stop "providers outModule outputFile"
  initSearchPath (←findSysroot)
  let some lp←IO.getEnv "H3_PINNED_TWO_LITE_LEAN_PATH" | stop "missing pinned actual selected core+standard path"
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
    `RectangularH3.Backwards107.YearEnd.TwoLite40.Core,
    `RectangularH3.Backwards107.YearEnd.TwoLite40.cap38]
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
  IO.println s!"EXACT_ACTUAL_EXTERNAL_TWOLITE_CORE_TERMS_DOCHECK_TRUE {checked.size}; original_inputs={keep.size}; no_additional_axioms"
GEN_EOF
cat > AuditSelectedTwoLiteCore.lean <<'SA_EOF'
import FBFCSelectedActualExternalTwoLite40CoreOnlyDec28
namespace RectangularH3.Backwards107.YearEnd
example (a b t:ℕ)(g:Fin a) : RectangularH3.Backwards107.YearEnd.TwoLite40.cap38 a b t g =
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b (RectangularH3.expected a b (RectangularH3.L a b+t))
 let P:=(finRotate a).symm
 max (d (P (P g))) (d (P (P (P g)))) := rfl
example (a b t:ℕ) : RectangularH3.Backwards107.YearEnd.TwoLite40.Core a b t ↔
 let c:=RectangularH3.L a b+t
 let r:=RectangularH3.expected a b c
 let m:=r/a
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let P:=(finRotate a).symm
 let sig:=r*(RectangularH3.L a b+c)-a*b*c
 b≤2*m ∧ m+1≤b ∧
 (∃ A B:Fin a→ℕ, (∀i,A i+B i=RectangularH3.PaperPencil.nativeSupplyU6 a b r i) ∧
    ∀i,A i+B (P i)=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c r sig i) ∧
 ∀g, let e:=c-b-d (P g)
     let cells:=r-b-d (P g)
     (0<d g ∧ 3*d g+2≤M g) ∧ 1≤e ∧ cells≤(b-M g)*e ∧
     M (P (P g))+M (P (P (P g)))+(e-1)*(RectangularH3.Backwards107.YearEnd.TwoLite40.cap38 a b t g)+RectangularH3.EarlyTransport46.balancedOwner100 a sig g≤cells := Iff.rfl
#print axioms RectangularH3.Backwards107.YearEnd.TwoLite40.Core
#print axioms RectangularH3.Backwards107.YearEnd.TwoLite40.cap38
end RectangularH3.Backwards107.YearEnd
SA_EOF
cat > "$M.lean" <<'PROOF_EOF'
import FBFCSelectedActualExternalTwoLite40CoreOnlyDec28
import U5GeneralPositiveOriginalPacketPlansOnExactExistingCoreOnlyDec28
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3 RectangularH3.Backwards107
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- Consume the actual original native canonical-flow/core and the accepted
    original all-owner packet theorem. The existing external V24 TwoLite40
    physical theorem uses a smaller real two-donor receiver cash requirement.
    No width lower bound is used; all original seats/cap/cell inequalities
    are retained. This is a proof-to-proof adapter, not a numerical screen. -/
theorem actual_original_core_supplies_the_existing_true_TwoLite40_core_dec28
 {a b t:ℕ}(ha:13≤a)
 (seats:RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26 a b t)
 (tiny:RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t):
 RectangularH3.Backwards107.YearEnd.TwoLite40.Core a b t := by
 let c:=L a b+t
 let r:=expected a b c
 let m:=r/a
 let D:=2*m-b
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a r
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b r
 let N:=finRotate a
 let P:=N.symm
 let sig:=r*(L a b+c)-a*b*c
 let sg:=RectangularH3.EarlyTransport46.balancedOwner100 a sig
 have ap:0<a:=by omega
 have room:=(RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.original_physical_core_supplies_all_actual_scalar_room_without_width tiny).1
 obtain ⟨A,B,flowS,flowZ,_⟩:=
   tiny193_real_two_receiver_fit_supplies_all_original_packet_plans_on_exact_existing_core_only_dec28 ha seats tiny
 unfold RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 at tiny
 dsimp only at tiny
 obtain ⟨pos,small,_,pay⟩:=tiny
 change 0<D at pos
 change D<14 at small
 have b2:b≤2*m:=by dsimp [D] at pos;omega
 have own(i:Fin a):m≤M i ∧ M i≤m+1 :=
   RectangularH3.EarlyTransport46.balanced_owner_bounds100 ap i
 have dBounds(i:Fin a):D≤d i ∧ d i≤D+2:=by
   have h:=own i
   have hh:=own (N i)
   change D≤M i+M (N i)-b ∧ M i+M (N i)-b≤D+2
   dsimp [D]
   omega
 have positive(i:Fin a):0<d i:=lt_of_lt_of_le pos (dBounds i).1
 have d15(i:Fin a):d i≤15:=by have h:=(dBounds i).2;omega
 have strictM(i:Fin a):M i<b:=by
   let di:=d (P i)
   have cell:=(pay i i).2.2.1
   have cash:=(pay i i).2.2.2
   change r-b-di≤(b-M i)*(c-b-di) at cell
   change 4*(m+1)+15*(a+30)+sg i≤r-b-di at cash
   exact RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.reverse_width_from_actual_core
     a b r m di (M i) (c-b-di) (sg i) cell cash
 have mb:m+1≤b:=by
   let i:Fin a:=⟨0,ap⟩
   have hm:=(own i).1
   have h:=strictM i
   omega
 unfold RectangularH3.Backwards107.YearEnd.TwoLite40.Core
 dsimp only
 refine ⟨b2,mb,⟨A,B,flowS,flowZ⟩,?_⟩
 intro g
 let e:=c-b-d (P g)
 let cells:=r-b-d (P g)
 let cap:=RectangularH3.Backwards107.YearEnd.TwoLite40.cap38 a b t g
 have elo:a≤e:=(pay g g).2.1.1
 have ehi:e≤a+30:=(pay g g).2.1.2
 have cell:cells≤(b-M g)*e:=(pay g g).2.2.1
 have cash:4*(m+1)+15*(a+30)+sg g≤cells:=(pay g g).2.2.2
 have csmall:cap≤15:=by
   change max (d (P (P g))) (d (P (P (P g))))≤15
   exact max_le (d15 _) (d15 _)
 have mult:(e-1)*cap≤15*(a+30):=calc
   (e-1)*cap≤(a+30)*15:=Nat.mul_le_mul (by omega) csmall
   _=15*(a+30):=Nat.mul_comm _ _
 have upperA: M (P (P g))≤m+1:=(own _).2
 have upperB: M (P (P (P g)))≤m+1:=(own _).2
 refine ⟨⟨positive g,room g⟩,by omega,cell,?_⟩
 change M (P (P g))+M (P (P (P g)))+(e-1)*cap+sg g≤cells
 omega
#print axioms actual_original_core_supplies_the_existing_true_TwoLite40_core_dec28
end
end RectangularH3.Backwards107.YearEnd
PROOF_EOF
cat > Audit.lean <<'AUDIT_EOF'
import FBFCOriginalCoreToActualExternalTwoLite40CoreDec28
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.Backwards107.YearEnd
example {a b t:ℕ}(ha:13≤a)
 (seats:u5OriginalRealTwoPacketSeatsDec26 a b t)
 (tiny:U5PositiveLowPhysicalCoreDec26 a b t):TwoLite40.Core a b t :=
 actual_original_core_supplies_the_existing_true_TwoLite40_core_dec28 ha seats tiny
#print axioms actual_original_core_supplies_the_existing_true_TwoLite40_core_dec28
end RectangularH3.Backwards107.YearEnd
AUDIT_EOF
cat > accepted-pure-fin-scalar-parents.json <<'PARENT_PIN_EOF'
[
  {
    "commit": "0c33aef1e267dcdbb2c4a8e42056fcdd0ce8dff3",
    "file": "161575874313-H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "archive_sha": "a2551e80dfe3f7a9821dd2fe445564a1a7f0fd6878ea0e99c6e611d3487f5583",
    "name": "FBFCExactNativeCyclicFlowMinPrefixDec28R2",
    "raw_sha": "41b9ba275c1b83c0f6aa5eb75bcd9ff71e1ad7aacd9179e0449709a8b57a9b6e",
    "source_sha": "887d5a57e8c2c91f0e9e662772ad47405680019dd56e959445320f7ee2ee6f9a",
    "members": 17,
    "expected_type_count": 12,
    "url": "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/0c33aef1e267dcdbb2c4a8e42056fcdd0ce8dff3/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161575874313-H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz.b64.txt"
  },
  {
    "commit": "cf85a1e5fbc17e32ff09e33c588904e26dbb741e",
    "file": "161582274360-H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "archive_sha": "46183ca84f2b21f4f50a03cb8a29121b31627da0a5a1b68db7e7c538e4af42ce",
    "name": "FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2",
    "raw_sha": "f1e99f37cd9a03628f8f3a2d8e282c22ff18b062be6531582a18779e87135326",
    "source_sha": "0e5fc08617dd3e5841d85a03ed98da99dfeb22e20dbb118db4dfaee513dadb96",
    "members": 20,
    "expected_type_count": 7,
    "url": "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/cf85a1e5fbc17e32ff09e33c588904e26dbb741e/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161582274360-H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz.b64.txt"
  },
  {
    "commit": "27f3590666c960504b56471ff7e288b1d3485c2c",
    "file": "161569770345-H3-FBFC-Width-Free-Native-Existing-Core-Scalars-Remote-Verified-Dec28.tar.xz.b64.txt",
    "archive_sha": "4cec6653fe2f9b5ec8f2491c63db84b948507e7e09e24c1ebcec4a55a3a7f652",
    "name": "FBFCWidthCoreScalarsDec28",
    "raw_sha": "79d49c04ef0c4aa9444048a44019f7b0c97c991686c00afd46f4b4516ba15866",
    "source_sha": "948625deb56fda393c066c814774abe58bb24f11822883fc3d7c6ae1f316b892",
    "members": 17,
    "expected_type_count": 4,
    "url": "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/27f3590666c960504b56471ff7e288b1d3485c2c/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161569770345-H3-FBFC-Width-Free-Native-Existing-Core-Scalars-Remote-Verified-Dec28.tar.xz.b64.txt"
  }
]
PARENT_PIN_EOF
cat > fetch-accepted-parents.py <<'PARENT_EOF'
import urllib.request,hashlib,tarfile,io,base64,json
from pathlib import Path
H=lambda b:hashlib.sha256(b).hexdigest()
for p in json.load(open('accepted-pure-fin-scalar-parents.json')):
 req=urllib.request.Request(p['url'],headers={'User-Agent':'H3 exact independent prior proof raw'})
 with urllib.request.urlopen(req,timeout=60) as r:
  assert r.status==200;s=r.read(1500000);assert len(s)<1500000
 b=base64.b64decode(s)
 assert H(b)==p['archive_sha'],(p['name'],H(b))
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  ms=t.getmembers();assert len(ms)==p['members']+1 and len({x.name for x in ms})==len(ms)
  assert all(x.isfile() and '/' not in x.name and x.size<4*1024*1024 for x in ms)
  rows=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
  assert len(rows)==p['members'] and {n for h,n in rows}=={x.name for x in ms}-{'SHA256SUMS'}
  assert all(H(t.extractfile(n).read())==h for h,n in rows)
  n=p['name'];raw=t.extractfile(n+'.olean').read();assert H(raw)==p['raw_sha']
  assert H(t.extractfile(n+'.lean').read())==p['source_sha']
  acc=t.extractfile('acceptance.log').read().decode()
  assert f'exact_types={p["expected_type_count"]}; kernel=independent;' in acc
  Path(n+'.olean').write_bytes(raw)
  if p['name']=='FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2':
   x=t.extractfile('mathlib-raw-pins.tsv').read()
   assert H(x)=='15c873e0047f587a59d2fd93e096fb26535d8fd02c13e8cd268113975f3c62d5'
   Path('fin-accepted-proof-facets.tsv').write_bytes(x)
  print('EXACT_PRIOR_INDEPENDENT_RAW',n,len(raw),H(raw),f'{len(rows)}/{len(rows)}',flush=True)
PARENT_EOF


printf '%s  %s\n' 309f89f117018b522138dd506465265315a8d9a6c9ddf7b288eea5a2acfadab4 "$GEN.lean" ed751a3ef09f2845b01745328b7f1c442bf33398739c31d897400798c2359051 AuditSelectedTwoLiteCore.lean 1169fdcb09b010458af64f6358ad81c1c956ba93ed847b2b4ffca387ef5f1e83 "$M.lean" 7f21f0c65578310dff537aa3e29181bf4791377428a87ccc09e98fdfdac8355f Audit.lean|sha256sum -c -|tee input-check.log
timeout 45 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$GEN.olean" "$GEN.lean" 2>&1|tee generator-strict-frontend.log
cat > exact-accepted-core-and-packet-pins.json <<'PARENT2_EOF'
{
  "core": {
    "commit": "6afe3ee5dd5f3b14d7ec612ec55bad4006eb778d",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161612224266-H3-FBFC-Actual-Original-Core-Canonical-Numerical-Complete-Physical-Pay-Room-On-Previously-Accepted-Exact-Selected-Dec28R5.tar.xz.b64.txt",
    "archive_bytes": 164024,
    "archive_sha": "20b3d6838d7c29bb740c0e5b9ced1c93339154ba6c1eb2aaa2edc5ad36c6b71e",
    "members": 26,
    "raw": {
      "FBFCActualOriginalCoreDefinitionsSelectedDec28.olean": [
        30304,
        "7c1c02e8da4748c1803555890809ee0c61cb5177163fcdbee1a84cf11053af6f"
      ],
      "FBFCNativeOriginalCoreNumericalEquivalenceDec28.olean": [
        196368,
        "fb91bd53262170c0e33799b602c89eae129bc90d5aef0dcdcdf326799c9d0cbc"
      ]
    }
  },
  "packet": {
    "commit": "cf2fb3a8035c304a28f6356bd8039fe61acd27dd",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/161622206302-H3-FBFC-Actual-Original-Canonical-All-Owner-Packet-Plans-Without-Extra-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "archive_bytes": 290144,
    "archive_sha": "35acc456514401e477c3900e0bc47375f14af28e59847bea9dfd74ad68faa6cb",
    "members": 23,
    "raw": {
      "FBFCSelectedOriginalNativePacketProofsDec28.olean": [
        411136,
        "ccaa9f39e5a81515ba6a6bc44c6bc28475c03c5c937f537ff8e376a190d377e5"
      ],
      "U5GeneralPositiveOriginalPacketPlansOnExactExistingCoreOnlyDec28.olean": [
        271264,
        "7eef653811262484f847ae5d26cd225f97f4f1cac0ab2e90d49f4abbf7fda2be"
      ]
    }
  }
}
PARENT2_EOF
cat > fetch-exact-accepted-core-and-packet.py <<'FETCH_EOF'
import urllib.request,hashlib,tarfile,io,base64,json,pathlib
H=lambda b:hashlib.sha256(b).hexdigest()
pins=json.load(open('exact-accepted-core-and-packet-pins.json'))
for key,p in pins.items():
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/'+p['path']
 with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'H3 exact prior actual core/packet'}),timeout=60)as r:
  assert r.status==200;s=r.read(700000);assert len(s)<700000
 b=base64.b64decode(b''.join(s.split()),validate=True);assert H(b)==p['archive_sha'] and len(b)==p['archive_bytes']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  ms=t.getmembers();assert len(ms)==p['members']+1 and len({x.name for x in ms})==len(ms)
  assert all(x.isfile() and '/' not in x.name and x.size<4*1024*1024 for x in ms)
  rs=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
  assert len(rs)==p['members'] and {n for h,n in rs}=={x.name for x in ms}-{'SHA256SUMS'}
  fs={n:t.extractfile(n).read() for h,n in rs}
  assert all(H(fs[n])==h for h,n in rs)
  assert fs['acceptance.log'].decode().startswith('CI_FBFC_' + ('actual_original_core_numerical_iff=accepted;' if key=='core' else 'actual_width_free_original_canonical_same_all_owner_packets=accepted;'))
  for n,(size,h) in p['raw'].items():
   raw=fs[n];assert len(raw)==size and H(raw)==h;pathlib.Path(n).write_bytes(raw)
  if key=='packet':
   raw=fs['complete-2601-proof-facets-pins.tsv'];assert H(raw)=='29b096ec17465e19336b2b5cc9bb68a3f4d09865fb1cb8ecd14b078931a3c47c'
   pathlib.Path('complete-2601-proof-facets-pins.tsv').write_bytes(raw)
 print('ACTUAL_PRIOR_ACCEPTED_CORE_OR_PACKET',key,p['archive_sha'],len(rs),'all original raw unchanged',flush=True)
FETCH_EOF
timeout 120 python3 fetch-accepted-parents.py |tee accepted-parents.log
timeout 120 python3 fetch-exact-accepted-core-and-packet.py|tee core-packet-parent.log
cat > exact-original-TwoLite40-raw-provider.json <<'OLD_PIN'
{
  "repo": "miracleyacchi-lab/open-math-research",
  "commit": "a38138f31a2ed39821d378e8a4f8690391c6044b",
  "dir": "friedland/h3/recovery-20261228",
  "archive_pins": {
    "H3_Cache40C.zip": {
      "total_bytes": 85492926,
      "partsize": 8000000,
      "part_count": 11,
      "wrapper_sha256": "b29d8691d51c14474236232dec9289fdd5defbeff89bce8654231d6d20ec6f85"
    }
  },
  "members": [
    {
      "archive": "H3_Cache40C.zip",
      "member": "middle40/TwoLite40.olean",
      "uncompressed_bytes": 2411008,
      "compressed_bytes": 871448,
      "header_offset": 21650904,
      "CRC": 3339934095,
      "expected_sha256": "fbe75881c5aa201048e049db78da1b8a9cf6deb50366098f5ed63e18e5715109"
    }
  ],
  "original_source_sha": "57fec77821b22859013d0c72921de5ffe2ef91c2b89b75573c407b9f46ddf5c6",
  "original_strict_and_K_log_sha": "641d1459d206bb4b41e31e649bf81bc211dbcb47cd93ac71d25125eb116d2261",
  "prior_origin": "actual old external TwoLite40.grid strict/std3/independent K PASS; this capsule selects Core and cap38 only"
}
OLD_PIN
cat > restore-TwoLite40-raw.py <<'RESTORE_EOF'
#!/usr/bin/env python3
"""Recover only exact named v395 nested members from fixed Git ZIP wrappers.
No local implicit large fetch: run explicitly in a suitably sized new remote staging dir.
Outer central metadata alone is not verification; full INNER expected SHA is mandatory.
The outer wrapper's historically fixed SHA is recorded but not claimed reverified."""
import sys,pathlib,urllib.request,zipfile,hashlib,struct,io,json,zlib,os
p=pathlib.Path
if sys.argv[1:] not in [ ['--actual-remote-recover'], [] ]:raise SystemExit('pass --actual-remote-recover')
if not sys.argv[1:]:raise SystemExit('metadata only unless explicitly invoked on adequate remote environment')
info=json.load((p(__file__).resolve().parent/'exact-original-TwoLite40-raw-provider.json').open())
dst=p.cwd()/'selected-TwoLite40-original-raw'
dst.mkdir(exist_ok=False)
base='https://raw.githubusercontent.com/'+info['repo']+'/'+info['commit']+'/'+info['dir']+'/'
def get(arch,part,start,length,actualpartsize):
 name=arch+'.part%03d'%part
 req=urllib.request.Request(base+name+'?range='+str(start)+'-'+str(length),headers={'Range':f'bytes={start}-{start+length-1}'})
 with urllib.request.urlopen(req,timeout=50) as r:
  assert r.status==206,(name,r.status)
  cr=r.headers['Content-Range']
  assert cr==f'bytes {start}-{start+length-1}/{actualpartsize}',(name,cr)
  b=r.read(length+1)
  assert len(b)==length,(name,len(b),length)
  return b
def stream(arch,start,length):
 w=info['archive_pins'][arch];q=w['partsize'];total=w['total_bytes'];assert 0<=start and start+length<=total
 while length:
  part,off=divmod(start,q);size=min(q,total-part*q);k=min(length,size-off,2*1024*1024)
  yield get(arch,part,off,k,size)
  start+=k;length-=k
def read(arch,start,n):return b''.join(stream(arch,start,n))
def metadata(arch):
 w=info['archive_pins'][arch];n=w['total_bytes'];tail=read(arch,n-min(65558,n),min(65558,n))
 e=tail.rfind(b'PK\x05\x06');assert e>=0
 x=struct.unpack_from('<4s4H2IH',tail,e);size,off=x[5:7];assert 0<size<4*1024*1024
 cen=read(arch,off,size);end=bytearray(tail[e:]);struct.pack_into('<L',end,16,0)
 return zipfile.ZipFile(io.BytesIO(cen+bytes(end)))
def materialize(item,zip0):
 arch=item['archive'];z=zip0.getinfo(item['member']);assert z.file_size==item['uncompressed_bytes'] and z.compress_size==item['compressed_bytes']
 assert z.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED);assert not (z.flag_bits&1)
 hdr=read(arch,z.header_offset,30);sig,*_=struct.unpack('<4s5H3I2H',hdr);assert sig==b'PK\x03\x04';nl,ex=struct.unpack_from('<2H',hdr,26)
 offset=z.header_offset+30+nl+ex
 nm=read(arch,z.header_offset+30,nl);assert nm.decode('utf-8' if z.flag_bits&2048 else 'cp437')==z.filename
 d=zlib.decompressobj(-15) if z.compress_type==zipfile.ZIP_DEFLATED else None
 sha=hashlib.sha256();crc=0;size=0
 target=dst/p(z.filename).name
 with target.open('xb')as f:
  for chunk in stream(arch,offset,z.compress_size):
   out=d.decompress(chunk) if d else chunk
   size+=len(out);assert size<=z.file_size
   sha.update(out);crc=zlib.crc32(out,crc);f.write(out)
  if d:
   out=d.flush();size+=len(out);assert size<=z.file_size
   sha.update(out);crc=zlib.crc32(out,crc);f.write(out);assert d.eof and not d.unused_data
 assert size==z.file_size and crc==z.CRC and sha.hexdigest()==item['expected_sha256'],(target,size,sha.hexdigest())
 print('ACTUAL_EXACT_INNER',target.name,size,sha.hexdigest(),flush=True)
for arch in info['archive_pins']:
 z=metadata(arch)
 for item in info['members']:
  if item['archive']==arch:materialize(item,z)
print('actual_original_TwoLite40_raw_SHA_verified=1/1; no old proof recheck yet')
RESTORE_EOF
timeout 90 python3 restore-TwoLite40-raw.py --actual-remote-recover|tee external-actual-original-raw.log
printf '%s  selected-TwoLite40-original-raw/TwoLite40.olean\n' fbe75881c5aa201048e049db78da1b8a9cf6deb50366098f5ed63e18e5715109|sha256sum -c -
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
export H3_PINNED_TWO_LITE_LEAN_PATH="$W:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$H3_PINNED_TWO_LITE_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_TWO_LITE_LEAN_PATH"
python3 - <<'FCT'|tee mathlib-raw-facet-check.log
import hashlib,pathlib,os
rows=pathlib.Path('complete-2601-proof-facets-pins.tsv').read_text().splitlines();assert len(rows)==2601 and len({x.split('\t')[2]for x in rows})==2601
paths=[pathlib.Path(x)for x in os.environ['H3_PINNED_TWO_LITE_LEAN_PATH'].split(':')];total=0
for row in rows:
 h,size,n=row.split('\t');p=next((q/n for q in paths if (q/n).is_file()),None)
 assert p and p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==h,n
 total+=int(size)
assert total==569045864
print('actual exact 2601 proof facets',total)
FCT
printf '%s\n' "$W/selected-TwoLite40-original-raw/TwoLite40.olean" > original-providers.txt
/usr/bin/time -f 'external_core_docheck_s=%e peak_rss_kib=%M exit=%x' -o selector.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$GEN.lean" original-providers.txt "$SEL" "$SEL.olean" 2>&1|tee selector.log
grep -F 'EXACT_ACTUAL_EXTERNAL_TWOLITE_CORE_TERMS_DOCHECK_TRUE' selector.log
/usr/bin/time -f 'selected_core_type_s=%e peak_rss_kib=%M exit=%x' -o selected-type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false AuditSelectedTwoLiteCore.lean 2>&1|tee selected-type-axioms.log
/usr/bin/time -f 'selected_core_K_s=%e peak_rss_kib=%M exit=%x' -o selected-kernel.metrics timeout 75 leanchecker -v "$SEL" 2>&1|tee selected-kernel.log
grep -Fx "replaying $SEL" selected-kernel.log
cat > audit-standard-named.py <<'AUDIT_STD'
import re,sys,json,pathlib
f=pathlib.Path(sys.argv[1]);s=f.read_text();expected=set(sys.argv[2:])
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",s,re.M)
assert len(rows)==len(expected) and set(n for n,_ in rows)==expected,rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows)
assert 'sorryAx' not in s and 'error:' not in s
f.with_suffix('.json').write_text(json.dumps(dict(verified_named_std3=rows),indent=2)+'\n')
AUDIT_STD
python3 audit-standard-named.py selected-type-axioms.log RectangularH3.Backwards107.YearEnd.TwoLite40.Core RectangularH3.Backwards107.YearEnd.TwoLite40.cap38
printf 'CI_FBFC_actual_external_TwoLite40_Core_and_cap38_original_exact=accepted; explicit_doCheck_true; exact_definitional_body_audit; independent_K; std3; no_grid_claim\n'|tee selected-acceptance.log
early=("$GEN.lean" "$SEL.olean" AuditSelectedTwoLiteCore.lean generator-strict-frontend.log selector.log selector.metrics selected-type-axioms.log selected-type-axioms.json selected-type.metrics selected-kernel.log selected-kernel.metrics selected-acceptance.log exact-original-TwoLite40-raw-provider.json restore-TwoLite40-raw.py external-actual-original-raw.log exact-accepted-core-and-packet-pins.json core-packet-parent.log mathlib-raw-facet-check.log complete-2601-proof-facets-pins.tsv fixed-pins.log lean.version runtime-check.log input-check.log)
sha256sum "${early[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
E=H3-FBFC-Actual-Original-External-TwoLite40-Core-And-Cap38-Exact-Selected-Bodies-Independent-K-Dec28.tar.xz
tar -cJf "$E" -- "${early[@]}" SHA256SUMS;emit_verified_return "$E" "$E"
/usr/bin/time -f 'new_TwoLite_core_strict_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1|tee strict.log
test -s "$M.olean"
/usr/bin/time -f 'exact_adapter_type_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1|tee type-axioms.log
python3 audit-standard-named.py type-axioms.log RectangularH3.Backwards107.YearEnd.actual_original_core_supplies_the_existing_true_TwoLite40_core_dec28
/usr/bin/time -f 'exact_adapter_K_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 75 leanchecker -v "$M" 2>&1|tee kernel.log
grep -Fx "replaying $M" kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log;then exit 5;fi
printf 'CI_FBFC_actual_original_core_implies_existing_true_external_TwoLite40_Core=accepted; no_width_assumption; all_original_actual_same_owner_packet_and_receiver_cash_retained; exact_type/std3/independent_K; external_grid_attachment_pending; no_cut\n'|tee acceptance.log
files=("$SEL.olean" "$M.lean" "$M.olean" Audit.lean strict.log type-axioms.log type-axioms.json kernel.log strict.metrics type.metrics kernel.metrics acceptance.log exact-original-TwoLite40-raw-provider.json exact-accepted-core-and-packet-pins.json accepted-pure-fin-scalar-parents.json core-packet-parent.log external-actual-original-raw.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log complete-2601-proof-facets-pins.tsv mathlib-raw-facet-check.log)
sha256sum "${files[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
A=H3-FBFC-Actual-Native-Original-Core-And-Accepted-Canonical-Packets-Imply-Existing-True-TwoLite40-Core-Without-Width-Strict-Type-Independent-K-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS;emit_verified_return "$A" "$A"
