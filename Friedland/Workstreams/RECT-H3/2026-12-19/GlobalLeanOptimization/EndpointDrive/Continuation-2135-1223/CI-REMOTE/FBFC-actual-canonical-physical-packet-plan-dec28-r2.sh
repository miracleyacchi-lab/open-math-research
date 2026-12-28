#!/usr/bin/env bash
# Exact all-owner physical packet plans using the accepted actual original
# canonical core/flow and old two original packet lemmas. Select only old
# needed exact proof terms, never import the old whole root.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-canonical-physical-packet-plan-r2-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=U5GeneralPositiveOriginalPacketPlansOnExactExistingCoreOnlyDec28
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=Rotate_Floor_Div_List_Basic lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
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

SEL=FBFCSelectedOriginalNativePacketProofsDec28
GEN=SelectExactOriginalFBFCPacketProofsDec28

cat > "$GEN.lean" <<'GEN_EOF'
import Lean.Replay
import Lean.Util.FoldConsts
open Lean

/- The input declarations are read from exact original raw module bytes.
   No research environment is imported; the destination starts from pinned
   standard Mathlib parents. Only the actual required arithmetic declaration
   closure is newly added, with explicit doCheck=true. -/
namespace H3ExactPacketSelection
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
end H3ExactPacketSelection
open H3ExactPacketSelection

unsafe def main (args:List String):IO Unit := do
  let [providers,out,file]:=args | stop "providers outModule outputFile"
  initSearchPath (←findSysroot)
  let some lp←IO.getEnv "H3_PINNED_PACKET_LEAN_PATH" | stop "missing pinned actual selected core+standard path"
  Lean.searchPathRef.set ((lp.splitOn ":").map System.FilePath.mk)
  let imports:Array Import := #[{module:=`FBFCActualOriginalCoreDefinitionsSelectedDec28},{module:=`Mathlib.Algebra.BigOperators.Group.List.Basic}]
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
    `RectangularH3.EarlyTransport46.balanced_owner_bounds100,
    `RectangularH3.PaperPencil.original_special_packet_two_destination_plan_dec25]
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
  IO.println s!"EXACT_ORIGINAL_PACKET_TERMS_DOCHECK_TRUE {checked.size}; original_inputs={keep.size}; no_additional_axioms"
GEN_EOF
cat > AuditSelectedPacket.lean <<'SA_EOF'
import FBFCSelectedOriginalNativePacketProofsDec28
example {a r:ℕ} (ha:0<a) (i:Fin a):
 r/a≤RectangularH3.EarlyTransport46.balancedOwner100 a r i ∧
 RectangularH3.EarlyTransport46.balancedOwner100 a r i≤r/a+1 :=
 RectangularH3.EarlyTransport46.balanced_owner_bounds100 ha i
example {m d ellA ellB x y:ℕ}
 (hd:0<d)(hm:3*d+2≤m)(ha:2*d+1≤ellA)(hb:2*d+1≤ellB)(mass:x+y=d*m) :
 ∃ A B:List ℕ,∃ z:ℕ,
 (A++B).sum+(2*d+1)=m ∧
 (∀u∈A++B,d+1≤u ∧ u≤2*d+1) ∧
 z≤d*(2*d+1) ∧ x=d*A.sum+z ∧ y=d*B.sum+(d*(2*d+1)-z) :=
 RectangularH3.PaperPencil.original_special_packet_two_destination_plan_dec25 hd hm ha hb mass
#check @RectangularH3.EarlyTransport46.balanced_owner_bounds100
#check @RectangularH3.PaperPencil.original_special_packet_two_destination_plan_dec25
#print axioms RectangularH3.EarlyTransport46.balanced_owner_bounds100
#print axioms RectangularH3.PaperPencil.original_special_packet_two_destination_plan_dec25
SA_EOF
cat > "$M.lean" <<'PROOF_EOF'
import FBFCSelectedOriginalNativePacketProofsDec28
import FBFCNativeOriginalCoreNumericalEquivalenceDec28
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3 RectangularH3.Backwards107
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem tiny193_real_two_receiver_fit_supplies_all_original_packet_plans_on_exact_existing_core_only_dec28
 {a b t:ℕ} (ha:13≤a) (hfit:RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26 a b t) (tiny:RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t) :
 let c:=L a b+t
 let R:=expected a b c
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a R
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b R
 let N:=finRotate a
 let ell:=fun g=>c-b-d (N.symm g)
 let sig:=R*(L a b+c)-a*b*c
 ∃ A B:Fin a→ℕ,
   (∀i,A i+B i=RectangularH3.PaperPencil.nativeSupplyU6 a b R i) ∧
   (∀i,A i+B (N.symm i)=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c R sig i) ∧
   ∀i,∃ P Q:List ℕ,∃ z:ℕ,
   (P++Q).sum+(2*d i+1)=M i ∧
   (∀u∈P++Q,d i+1≤u ∧ u≤2*d i+1) ∧
   2*d i+1≤ell (N (N i)) ∧ 2*d i+1≤ell (N (N (N i))) ∧
   z≤d i*(2*d i+1) ∧ A i=d i*P.sum+z ∧ B i=d i*Q.sum+(d i*(2*d i+1)-z) := by
 let c:=L a b+t
 let R:=expected a b c
 let m:=R/a
 let D:=2*m-b
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a R
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b R
 let N:=finRotate a
 let ell:=fun g=>c-b-d (N.symm g)
 let sig:=R*(L a b+c)-a*b*c
 dsimp only
 have hcheck:=(RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_core_iff_verified_canonical_check ha).mp tiny
 unfold RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.CoreCheck at hcheck
 dsimp only at hcheck
 rcases hcheck with ⟨D3,_,flowS,flowZ,_⟩
 let U:=RectangularH3.PaperPencil.nativeSupplyU6 a b R
 let Z:=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c R sig
 let A:=RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.A U Z
 let B:=RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.B U Z
 have allRoom:=(RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.original_physical_core_supplies_all_actual_scalar_room_without_width tiny).1
 change 0<D at D3
 have ap:0<a:=by omega
 have Ddef:D=2*m-b:=rfl
 have own(i:Fin a):m≤M i ∧ M i≤m+1:=RectangularH3.EarlyTransport46.balanced_owner_bounds100 ap i
 have bounds(i:Fin a):D≤d i ∧ d i≤D+2:=by
   have a1:=own i
   have a2:=own (N i)
   change D≤M i+M (N i)-b ∧ M i+M (N i)-b≤D+2
   omega
 have fit(i:Fin a):2*d i+1≤ell (N (N i)) ∧ 2*d i+1≤ell (N (N (N i))):=hfit i
 refine ⟨A,B,flowS,flowZ,?_⟩
 intro i
 have hd:0<d i:=by have:=bounds i;omega
 have hm:3*d i+2≤M i:=allRoom i
 have mass:A i+B i=d i*M i:=by
   have h:=flowS i
   change A i+B i=M i*d i at h
   exact h.trans (Nat.mul_comm _ _)
 obtain ⟨P,Q,z,sz,br,cap,hA,hB⟩:=
   RectangularH3.PaperPencil.original_special_packet_two_destination_plan_dec25 hd hm (fit i).1 (fit i).2 mass
 exact ⟨P,Q,z,sz,br,(fit i).1,(fit i).2,cap,hA,hB⟩
#print axioms tiny193_real_two_receiver_fit_supplies_all_original_packet_plans_on_exact_existing_core_only_dec28
end
end RectangularH3.Backwards107.YearEnd
PROOF_EOF
cat > Audit.lean <<'AUDIT_EOF'
import U5GeneralPositiveOriginalPacketPlansOnExactExistingCoreOnlyDec28
open RectangularH3 RectangularH3.Backwards107
example
 {a b t:ℕ} (ha:13≤a) (hfit:RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26 a b t) (tiny:RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26 a b t) :
 let c:=L a b+t
 let R:=expected a b c
 let M:=RectangularH3.EarlyTransport46.balancedOwner100 a R
 let d:=RectangularH3.EarlyTransport46.thirdDegree100 a b R
 let N:=finRotate a
 let ell:=fun g=>c-b-d (N.symm g)
 let sig:=R*(L a b+c)-a*b*c
 ∃ A B:Fin a→ℕ,
   (∀i,A i+B i=RectangularH3.PaperPencil.nativeSupplyU6 a b R i) ∧
   (∀i,A i+B (N.symm i)=RectangularH3.PaperPencil.nativeZtoTwoU6 a b c R sig i) ∧
   ∀i,∃ P Q:List ℕ,∃ z:ℕ,
   (P++Q).sum+(2*d i+1)=M i ∧
   (∀u∈P++Q,d i+1≤u ∧ u≤2*d i+1) ∧
   2*d i+1≤ell (N (N i)) ∧ 2*d i+1≤ell (N (N (N i))) ∧
   z≤d i*(2*d i+1) ∧ A i=d i*P.sum+z ∧ B i=d i*Q.sum+(d i*(2*d i+1)-z) :=
 RectangularH3.Backwards107.YearEnd.tiny193_real_two_receiver_fit_supplies_all_original_packet_plans_on_exact_existing_core_only_dec28 ha hfit tiny
#print axioms RectangularH3.Backwards107.YearEnd.tiny193_real_two_receiver_fit_supplies_all_original_packet_plans_on_exact_existing_core_only_dec28
AUDIT_EOF
cat > extra-list-proof-facets.tsv <<'FACETS_EOF'
b1f2808cca1cec4a446a9c1602f4bf00582bfa897248bb07375f69b38b965497	273584	Mathlib/Algebra/BigOperators/Group/List/Basic.olean
0f1c8302bbb1f72164162b5fad36cd7acb44ffccc99e003495bec998d6fb417b	1078792	Mathlib/Algebra/BigOperators/Group/List/Basic.olean.private
4b6147c09bb4d6eae6a70d43c0ad66a21301b82b2d1314f5ebf398e43fc44d39	31200	Mathlib/Algebra/BigOperators/Group/List/Basic.olean.server
2f14233caf2c9d63785fb823d3821a78eb8331fd08c68f3d14afdf4329727a70	77872	Mathlib/Algebra/BigOperators/Group/List/Defs.olean
005a58096ab5618a12a057a3c95cc81d38c14dfdf9d48b9b5ad62856fcdc913e	92048	Mathlib/Algebra/BigOperators/Group/List/Defs.olean.private
e48336a8193bbe34a23748b36e76c4d51e02e5dfc66698eb53a7c3979b656c57	4360	Mathlib/Algebra/BigOperators/Group/List/Defs.olean.server
FACETS_EOF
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

printf '%s  %s\n' 06aa2d0381de440661c685a0ad58595ee739b8f253af07d6760bc561e3634cf7 "$GEN.lean" 670482a7ea5a296b214f10570da2bdd884e889e54a1bfd91c8839de8c9a6290a AuditSelectedPacket.lean 66d59068f64d1aa7d4973fac3e29b6c78c5657536d1c1930c14aff2c90b54222 "$M.lean" 2cf271b92db6b70a6b6e2e97e20a8e1199baf10491002c34b1945ba82615b0e5 Audit.lean 482434249dd58dc56f9dfd467ba298829237d59a26304df5fef64bb7f00169dd extra-list-proof-facets.tsv|sha256sum -c -|tee input-check.log
timeout 45 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$GEN.olean" "$GEN.lean" 2>&1|tee generator-strict-frontend.log
cat > exact-actual-core-parent-and-original-donor-pins.json <<'PIN_EOF'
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
  "donor": {
    "commit": "14cc2eba536cda77c6b901221ff2075a1865fa90",
    "path": "Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Donors/H3-FBFC-Three-Exact-Previously-Accepted-Original-Packet-Width-Donor-Raw-Subset-For-Selective-K-Dec28.tar.xz.b64.txt",
    "archive_bytes": 313740,
    "archive_sha": "dc36f9e158a3abb8f21acc60cbf68daaf8a9b58276287c3b6349cf3dcab8a647",
    "members": 6,
    "raw": {
      "EarlyBalancedOwners100.olean": [
        429984,
        "c31da60e0ed4e92021de68cc658717daaaf692ae16e73ab2b368198b374b4c24"
      ],
      "TrueTinySpecialPacketAvoidsExceptional736Dec25R2.olean": [
        322744,
        "ef7f97ca6b95b54d3271489a4fae7ad1c674d81fd2e05432007703835c67645e"
      ],
      "TrueTwoDestinationPacketPartitionDec25R3.olean": [
        495328,
        "b12ff74ae902f3cc686ed83399b4010cb2a2ee3cda4a684290f52fe389ec486b"
      ]
    }
  }
}
PIN_EOF
cat > fetch-exact-actual-core-and-packet-donors.py <<'FETCH_EOF'
import urllib.request,hashlib,tarfile,io,base64,json,pathlib
H=lambda b:hashlib.sha256(b).hexdigest()
pins=json.load(open('exact-actual-core-parent-and-original-donor-pins.json'))
def get(p):
 url='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+p['commit']+'/'+p['path']
 with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'H3 exact packet original donor and accepted core'}),timeout=60)as r:
  assert r.status==200;s=r.read(700000);assert len(s)<700000
 b=base64.b64decode(b''.join(s.split()),validate=True)
 assert H(b)==p['archive_sha'] and len(b)==p['archive_bytes']
 with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
  ms=t.getmembers();assert len(ms)==p['members']+1 and len({x.name for x in ms})==len(ms)
  assert all(x.isfile() and '/' not in x.name and x.size<4*1024*1024 for x in ms)
  rows=[x.split('  ',1)for x in t.extractfile('SHA256SUMS').read().decode().splitlines()]
  assert len(rows)==p['members'] and {n for h,n in rows}=={x.name for x in ms}-{'SHA256SUMS'}
  fs={n:t.extractfile(n).read() for h,n in rows}
  assert all(H(fs[n])==h for h,n in rows)
 return fs
core=get(pins['core']);assert core['acceptance.log'].decode().startswith('CI_FBFC_actual_original_core_numerical_iff=accepted;')
for n,(size,h) in pins['core']['raw'].items():
 b=core[n];assert len(b)==size and H(b)==h;pathlib.Path(n).write_bytes(b)
x=core['complete-2394-proof-facets-pins.tsv'];assert H(x)=='3fea19dce7a7239209c397669c2293bdcbd834950d6b6f15fbd1ff62db1819c0'
pathlib.Path('complete-2394-proof-facets-pins.tsv').write_bytes(x)
orig=get(pins['donor']);pathlib.Path('original-packet-donors').mkdir()
for n,(size,h) in pins['donor']['raw'].items():
 b=orig[n];assert len(b)==size and H(b)==h;pathlib.Path('original-packet-donors',n).write_bytes(b)
pathlib.Path('ORIGINAL-PROVENANCE.json').write_bytes(orig['ORIGINAL-PROVENANCE.json'])
print('ACTUAL_PREVIOUS_CORE_AND_3_ORIGINAL_DONORS_EXACT_26_AND_6_MEMBERS_NO_PRIOR_CORE_REPLAY',flush=True)
FETCH_EOF
timeout 120 python3 fetch-accepted-parents.py | tee accepted-parents.log
timeout 120 python3 fetch-exact-actual-core-and-packet-donors.py | tee actual-core-and-donors.log
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div Mathlib.Algebra.BigOperators.Group.List.Basic
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP"
export H3_PINNED_PACKET_LEAN_PATH="$W:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$H3_PINNED_PACKET_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_PACKET_LEAN_PATH"
python3 - <<'CHECK_FACETS'|tee mathlib-raw-facet-check.log
from pathlib import Path
import hashlib,os
a=Path('complete-2394-proof-facets-pins.tsv').read_text().splitlines();b=Path('extra-list-proof-facets.tsv').read_text().splitlines()
assert len(a)==2394 and len(b)==6 and not set(a)&set(b)
rows=a+b;paths=[Path(x) for x in os.environ['H3_PINNED_PACKET_LEAN_PATH'].split(':')];total=0
assert len({x.split('\t')[2] for x in rows})==2400
for row in rows:
 sha,size,name=row.split('\t');p=next((x/name for x in paths if (x/name).is_file()),None)
 assert p is not None,(name,'MISSING PINNED MATHLIB FACET')
 assert p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==sha,name
 total+=int(size)
assert total==530986584
Path('complete-2400-proof-facets-pins.tsv').write_text('\n'.join(rows)+'\n')
print('fixed_standard_proof_facets_2400_of_2400; 800 raw/private/server triples; exact_bytes='+str(total))
CHECK_FACETS
find "$W/original-packet-donors" -maxdepth 1 -type f -name '*.olean'|sort > original-providers.txt
/usr/bin/time -f 'selected_packet_docheck_s=%e peak_rss_kib=%M exit=%x' -o selector.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$GEN.lean" original-providers.txt "$SEL" "$SEL.olean" 2>&1|tee selector.log
grep -F 'EXACT_ORIGINAL_PACKET_TERMS_DOCHECK_TRUE' selector.log
/usr/bin/time -f 'selected_packet_exact_types_s=%e peak_rss_kib=%M exit=%x' -o selected-type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false AuditSelectedPacket.lean 2>&1|tee selected-type-axioms.log
/usr/bin/time -f 'selected_packet_K_s=%e peak_rss_kib=%M exit=%x' -o selected-kernel.metrics timeout 75 leanchecker -v "$SEL" 2>&1|tee selected-kernel.log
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
python3 audit-standard-named.py selected-type-axioms.log RectangularH3.EarlyTransport46.balanced_owner_bounds100 RectangularH3.PaperPencil.original_special_packet_two_destination_plan_dec25
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' selected-type-axioms.log selected-kernel.log;then exit 8;fi
printf 'CI_FBFC_prior_original_packet_terms=accepted; original_body_exact_doCheck_true; independent_K; named_exact_types=2; std3; no_new_grid_or_cut\n'|tee selected-acceptance.log
early=("$GEN.lean" "$SEL.olean" AuditSelectedPacket.lean generator-strict-frontend.log selector.log selector.metrics selected-type-axioms.log selected-type-axioms.json selected-type.metrics selected-kernel.log selected-kernel.metrics selected-acceptance.log original-providers.txt ORIGINAL-PROVENANCE.json exact-actual-core-parent-and-original-donor-pins.json fetch-exact-actual-core-and-packet-donors.py actual-core-and-donors.log mathlib-raw-facet-check.log complete-2400-proof-facets-pins.tsv fixed-pins.log lean.version runtime-check.log input-check.log)
sha256sum "${early[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
EARLY=H3-FBFC-Selected-Exact-Previously-Accepted-Original-Packet-Plan-Proof-Terms-Stock-Kernel-Type-Independent-K-Dec28.tar.xz
tar -cJf "$EARLY" -- "${early[@]}" SHA256SUMS;emit_verified_return "$EARLY" "$EARLY"
# Actual newly generalized original packet proof, using actual canonical core.
 /usr/bin/time -f 'new_packet_strict_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1|tee strict.log
test -s "$M.olean"
 /usr/bin/time -f 'new_packet_exact_type_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1|tee type-axioms.log
python3 audit-standard-named.py type-axioms.log RectangularH3.Backwards107.YearEnd.tiny193_real_two_receiver_fit_supplies_all_original_packet_plans_on_exact_existing_core_only_dec28
 /usr/bin/time -f 'new_packet_independent_K_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 75 leanchecker -v "$M" 2>&1|tee kernel.log
grep -Fx "replaying $M" kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log;then exit 9;fi
printf 'CI_FBFC_actual_width_free_original_canonical_same_all_owner_packets=accepted; exact_new_type=1; independent_K; standard3; original_two_cyclic_receiver_seats_and_full_true_core_retained; no_extra_width; no_GridSpan_or_cut_claim\n'|tee acceptance.log
files=("$SEL.olean" "$M.lean" "$M.olean" Audit.lean strict.log type-axioms.log type-axioms.json kernel.log strict.metrics type.metrics kernel.metrics acceptance.log exact-actual-core-parent-and-original-donor-pins.json accepted-pure-fin-scalar-parents.json fetch-exact-actual-core-and-packet-donors.py actual-core-and-donors.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log complete-2400-proof-facets-pins.tsv mathlib-raw-facet-check.log)
sha256sum "${files[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
A=H3-FBFC-Actual-Original-Canonical-All-Owner-Packet-Plans-Without-Extra-Width-Strict-Type-Independent-K-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS;emit_verified_return "$A" "$A"
