#!/usr/bin/env bash
# Exact original core arithmetic declaration replay and actual native canonical-flow iff.
# Only selected true original raw definitions; no whole GridSpan or official-root cut.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-original-core-exact-replay-r3-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=FBFCNativeOriginalCoreNumericalEquivalenceDec28
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=Rotate_and_Floor_Div lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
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

SEL=FBFCActualOriginalCoreDefinitionsSelectedDec28
GEN=SelectExactOriginalFBCoreDefinitionsDec28
cat > AuditSelected.lean <<'SELECTAUDIT_EOF'
import FBFCActualOriginalCoreDefinitionsSelectedDec28
#check @RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
#print axioms RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
#check @RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26
#print axioms RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26
#check @RectangularH3.L
#print axioms RectangularH3.L
#check @RectangularH3.expected
#print axioms RectangularH3.expected
#check @RectangularH3.EarlyTransport46.balancedOwner100
#print axioms RectangularH3.EarlyTransport46.balancedOwner100
#check @RectangularH3.EarlyTransport46.thirdDegree100
#print axioms RectangularH3.EarlyTransport46.thirdDegree100
#check @RectangularH3.PaperPencil.nativeSupplyU6
#print axioms RectangularH3.PaperPencil.nativeSupplyU6
#check @RectangularH3.PaperPencil.nativeZtoTwoU6
#print axioms RectangularH3.PaperPencil.nativeZtoTwoU6
SELECTAUDIT_EOF
cat > selected-audit-decls.txt <<'SELECTDECLS_EOF'
RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26
RectangularH3.L
RectangularH3.expected
RectangularH3.EarlyTransport46.balancedOwner100
RectangularH3.EarlyTransport46.thirdDegree100
RectangularH3.PaperPencil.nativeSupplyU6
RectangularH3.PaperPencil.nativeZtoTwoU6
SELECTDECLS_EOF
cat > "$GEN.lean" <<'GEN_EOF'
import Lean.Replay
import Lean.Util.FoldConsts
open Lean

/- The input declarations are read from exact original raw module bytes.
   No research environment is imported; the destination starts from pinned
   standard Mathlib parents. Only the actual required arithmetic declaration
   closure is newly added, with explicit doCheck=true. -/
namespace H3ExactCoreSelection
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
end H3ExactCoreSelection
open H3ExactCoreSelection

unsafe def main (args:List String):IO Unit := do
  let [providers,out,file]:=args | stop "providers outModule outputFile"
  initSearchPath (←findSysroot)
  let some lp←IO.getEnv "H3_PINNED_CORE_LEAN_PATH" | stop "missing pinned standard path"
  Lean.searchPathRef.set ((lp.splitOn ":").map System.FilePath.mk)
  let imports:Array Import := #[{module:=`Mathlib.Logic.Equiv.Fin.Rotate},{module:=`Mathlib.Algebra.Order.Floor.Div}]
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
    `RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26,
    `RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26,
    `RectangularH3.L,`RectangularH3.expected,
    `RectangularH3.EarlyTransport46.balancedOwner100,
    `RectangularH3.EarlyTransport46.thirdDegree100,
    `RectangularH3.PaperPencil.nativeSupplyU6,
    `RectangularH3.PaperPencil.nativeZtoTwoU6]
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
  IO.println s!"EXACT_ORIGINAL_DEFINITIONS_DOCHECK_TRUE {checked.size}; original_inputs={keep.size}; no_additional_axioms"
GEN_EOF
cat > "$M.lean" <<'PROOF_EOF'
import FBFCActualOriginalCoreDefinitionsSelectedDec28
import FBFCWidthCoreScalarsDec28
import FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil RectangularH3.EarlyTransport46
namespace RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28

/-- The verified canonical two-way native flow. The original recognized
    Fin owner labels and their exact rotation are retained. -/
def B {a:ℕ} (U Z:Fin a→ℕ) (i:Fin a):ℕ :=
  RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerB U Z i
def A {a:ℕ} (U Z:Fin a→ℕ) (i:Fin a):ℕ :=
  RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actualCanonicalOwnerA U Z i

/-- Every required numerical physical receiver inequality remains the actual
original unwindowed core condition. Only the existential two-way flow is paid
by our explicit A/B values and their complete exact check. -/
def CoreCheck (a b t:ℕ):Prop :=
  let c:=L a b+t
  let r:=expected a b c
  let m:=r/a
  let D:=2*m-b
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  let N:=finRotate a
  let sig:=r*(L a b+c)-a*b*c
  let sg:=balancedOwner100 a sig
  let U:=nativeSupplyU6 a b r
  let Z:=nativeZtoTwoU6 a b c r sig
  0<D ∧ D<14 ∧
  (∀i,A U Z i+B U Z i=U i) ∧
  (∀i,A U Z i+B U Z (N.symm i)=Z i) ∧
  ∀ i g:Fin a,
    let ell:=c-b-d (N.symm g)
    (3≤(M i-3)/(d i+1) ∧ M i≤((M i-3)/(d i+1))*ell) ∧
    (a≤ell ∧ ell≤a+30) ∧
    r-b-d (N.symm g)≤(b-M g)*ell ∧
    4*(m+1)+15*(a+30)+sg g≤r-b-d (N.symm g)

theorem actual_original_positive_core_from_the_verified_direct_integer_flow
    {a b t:ℕ}(h:CoreCheck a b t):U5PositiveLowPhysicalCoreDec26 a b t := by
  unfold CoreCheck at h
  unfold U5PositiveLowPhysicalCoreDec26
  dsimp only at h ⊢
  obtain ⟨pos,small,flowS,flowZ,rest⟩:=h
  let c:=L a b+t
  let r:=expected a b c
  let sig:=r*(L a b+c)-a*b*c
  let U:=nativeSupplyU6 a b r
  let Z:=nativeZtoTwoU6 a b c r sig
  exact ⟨pos,small,⟨A U Z,B U Z,flowS,flowZ⟩,rest⟩

theorem actual_original_core_iff_verified_canonical_check
    {a b t:ℕ}(ha:13≤a):
    U5PositiveLowPhysicalCoreDec26 a b t↔CoreCheck a b t := by
  constructor
  · intro h
    unfold U5PositiveLowPhysicalCoreDec26 at h
    unfold CoreCheck
    dsimp only at h ⊢
    obtain ⟨pos,small,⟨W,V,flowS,flowZ⟩,rest⟩:=h
    let c:=L a b+t
    let r:=expected a b c
    let sig:=r*(L a b+c)-a*b*c
    let U:=nativeSupplyU6 a b r
    let Z:=nativeZtoTwoU6 a b c r sig
    have flow:=(RectangularH3.Backwards107.YearEnd.FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.actual_original_Fin_owner_flow_iff_canonical
      (n:=a) (by omega : 0<a) U Z).mp ⟨W,V,flowS,flowZ⟩
    exact ⟨pos,small,flow.1,flow.2,rest⟩
  · exact actual_original_positive_core_from_the_verified_direct_integer_flow

def ValidCheck (a b t:ℕ):Prop :=
  13≤a ∧ u5OriginalRealTwoPacketSeatsDec26 a b t ∧ CoreCheck a b t

instance (a b t:ℕ):Decidable (ValidCheck a b t):=by
  unfold ValidCheck u5OriginalRealTwoPacketSeatsDec26 CoreCheck
  dsimp only
  infer_instance

def ready (a b t:ℕ):Bool:=decide (ValidCheck a b t)

theorem exact_actual_ready_boolean_iff_original_seats_and_core {a b t:ℕ} :
    ready a b t=true↔
    13≤a ∧ u5OriginalRealTwoPacketSeatsDec26 a b t ∧ U5PositiveLowPhysicalCoreDec26 a b t := by
  constructor
  · intro h
    have h':ValidCheck a b t:=of_decide_eq_true h
    exact ⟨h'.1,h'.2.1,(actual_original_core_iff_verified_canonical_check h'.1).mpr h'.2.2⟩
  · rintro ⟨ha,seat,core⟩
    exact decide_eq_true (show ValidCheck a b t from
      ⟨ha,seat,(actual_original_core_iff_verified_canonical_check ha).mp core⟩)


theorem original_physical_core_supplies_all_actual_scalar_room_without_width
    {a b t:ℕ}(tiny:U5PositiveLowPhysicalCoreDec26 a b t):
    let c:=L a b+t
    let r:=expected a b c
    let M:=balancedOwner100 a r
    let d:=thirdDegree100 a b r
    (∀i,3*d i+2≤M i) ∧ (∀i,M i≤b) := by
  unfold U5PositiveLowPhysicalCoreDec26 at tiny
  dsimp only at tiny ⊢
  obtain ⟨_,_,_,pay⟩:=tiny
  let c:=L a b+t
  let r:=expected a b c
  let m:=r/a
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  let N:=finRotate a
  let sig:=r*(L a b+c)-a*b*c
  let sg:=balancedOwner100 a sig
  let dp:=fun i=>d (N.symm i)
  let ell:=fun i=>c-b-dp i
  exact RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.exact_all_native_owner_scalar_room_from_the_actual_core
    (a:=a) (b:=b) (r:=r) (m:=m) M d dp ell sg
    (fun i=>(pay i i).1.1) (fun i=>(pay i i).2.2.1) (fun i=>(pay i i).2.2.2)

#check @actual_original_core_iff_verified_canonical_check
#check @exact_actual_ready_boolean_iff_original_seats_and_core
#check @original_physical_core_supplies_all_actual_scalar_room_without_width
#print axioms actual_original_positive_core_from_the_verified_direct_integer_flow
#print axioms actual_original_core_iff_verified_canonical_check
#print axioms exact_actual_ready_boolean_iff_original_seats_and_core
#print axioms original_physical_core_supplies_all_actual_scalar_room_without_width
end RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28
PROOF_EOF
cat > Audit.lean <<'AUDIT_EOF'
import FBFCNativeOriginalCoreNumericalEquivalenceDec28
open RectangularH3 RectangularH3.Backwards107 RectangularH3.EarlyTransport46
open RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28
namespace H3NativeOriginalCoreActualTypeAuditDec28
example {a b t:ℕ} : CoreCheck a b t→U5PositiveLowPhysicalCoreDec26 a b t :=
 actual_original_positive_core_from_the_verified_direct_integer_flow
example {a b t:ℕ} (ha:13≤a) : U5PositiveLowPhysicalCoreDec26 a b t↔CoreCheck a b t :=
 actual_original_core_iff_verified_canonical_check ha
example {a b t:ℕ} : ready a b t=true↔
  13≤a ∧ u5OriginalRealTwoPacketSeatsDec26 a b t ∧ U5PositiveLowPhysicalCoreDec26 a b t :=
 exact_actual_ready_boolean_iff_original_seats_and_core
example {a b t:ℕ} (tiny:U5PositiveLowPhysicalCoreDec26 a b t):
    let c:=L a b+t
    let r:=expected a b c
    let M:=balancedOwner100 a r
    let d:=thirdDegree100 a b r
    (∀i,3*d i+2≤M i) ∧ (∀i,M i≤b) :=
 original_physical_core_supplies_all_actual_scalar_room_without_width tiny
end H3NativeOriginalCoreActualTypeAuditDec28
#check @RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
#print axioms RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
#check @RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26
#print axioms RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26
#check @RectangularH3.L
#print axioms RectangularH3.L
#check @RectangularH3.expected
#print axioms RectangularH3.expected
#check @RectangularH3.EarlyTransport46.balancedOwner100
#print axioms RectangularH3.EarlyTransport46.balancedOwner100
#check @RectangularH3.EarlyTransport46.thirdDegree100
#print axioms RectangularH3.EarlyTransport46.thirdDegree100
#check @RectangularH3.PaperPencil.nativeSupplyU6
#print axioms RectangularH3.PaperPencil.nativeSupplyU6
#check @RectangularH3.PaperPencil.nativeZtoTwoU6
#print axioms RectangularH3.PaperPencil.nativeZtoTwoU6
#check @RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_positive_core_from_the_verified_direct_integer_flow
#print axioms RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_positive_core_from_the_verified_direct_integer_flow
#check @RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_core_iff_verified_canonical_check
#print axioms RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_core_iff_verified_canonical_check
#check @RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.exact_actual_ready_boolean_iff_original_seats_and_core
#print axioms RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.exact_actual_ready_boolean_iff_original_seats_and_core
#check @RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.original_physical_core_supplies_all_actual_scalar_room_without_width
#print axioms RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.original_physical_core_supplies_all_actual_scalar_room_without_width
AUDIT_EOF
cat > audit-decls.txt <<'DECLS_EOF'
RectangularH3.Backwards107.YearEnd.U5PositiveLowPhysicalCoreDec26
RectangularH3.Backwards107.YearEnd.u5OriginalRealTwoPacketSeatsDec26
RectangularH3.L
RectangularH3.expected
RectangularH3.EarlyTransport46.balancedOwner100
RectangularH3.EarlyTransport46.thirdDegree100
RectangularH3.PaperPencil.nativeSupplyU6
RectangularH3.PaperPencil.nativeZtoTwoU6
RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_positive_core_from_the_verified_direct_integer_flow
RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.actual_original_core_iff_verified_canonical_check
RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.exact_actual_ready_boolean_iff_original_seats_and_core
RectangularH3.Backwards107.YearEnd.FBFCNativeOriginalCoreNumericalEquivalenceDec28.original_physical_core_supplies_all_actual_scalar_room_without_width
DECLS_EOF
cat > restore-nested.py <<'RESTORE_EOF'
#!/usr/bin/env python3
"""Recover only exact named v395 nested members from fixed Git ZIP wrappers.
No local implicit large fetch: run explicitly in a suitably sized new remote staging dir.
Outer central metadata alone is not verification; full INNER expected SHA is mandatory.
The outer wrapper's historically fixed SHA is recorded but not claimed reverified."""
import sys,pathlib,urllib.request,zipfile,hashlib,struct,io,json,zlib,os
p=pathlib.Path
if sys.argv[1:] not in [ ['--actual-remote-recover'], [] ]:raise SystemExit('pass --actual-remote-recover')
if not sys.argv[1:]:raise SystemExit('metadata only unless explicitly invoked on adequate remote environment')
info=json.load((p(__file__).resolve().parent/'v395-544-exact-git-nested-provider-metadata.json').open())
dst=p.cwd()/'nested-v395-544-recovered'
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
  part,off=divmod(start,q);size=min(q,total-part*q);k=min(length,size-off,8*1024*1024)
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
print('actual_selected_inner_archive_hashes=2/2; selected_raw_members_need_individual_expected_sha_check')
RESTORE_EOF
cat > v395-544-exact-git-nested-provider-metadata.json <<'LOCATOR_EOF'
{
  "repo": "miracleyacchi-lab/open-math-research",
  "commit": "a38138f31a2ed39821d378e8a4f8690391c6044b",
  "dir": "friedland/h3/recovery-20261228",
  "archive_pins": {
    "H3-Mid-0.zip": {
      "total_bytes": 361521382,
      "partsize": 8000000,
      "part_count": 46,
      "wrapper_sha256": "ae59792cacc78c55829bbbed8b9d31fe64fafe3d9ef32dc29b64fac577363a3c",
      "central_metadata_confirmed": true,
      "actual_whole_wrapper_readback": false
    },
    "H3-Mid-1.zip": {
      "total_bytes": 372836760,
      "partsize": 8000000,
      "part_count": 47,
      "wrapper_sha256": "56b31f8eb61e1efb772cd96e2679751ce856377880ef6bd8a144d8799e407cd6",
      "central_metadata_confirmed": true,
      "actual_whole_wrapper_readback": false
    }
  },
  "members": [
    {
      "archive": "H3-Mid-1.zip",
      "member": "3147b7c16818/H3-Reset-v395-75504-Official-Only-Remaining544-20261227-part06of07.tar.zst",
      "uncompressed_bytes": 23955157,
      "compressed_bytes": 23889086,
      "expected_sha256": "3147b7c16818c2c20d9fc8f0c5a55cb98bf00d4dfe3144899adca17c71ec00a7",
      "physical_raw_count": 207,
      "actual_remote_member_readback": false,
      "source_existing_receipt": "restored-h3-1227/meta-verified/remote-separated-2221-physical-results.json",
      "metadata_only": "HTTP206 raw Git central directory, exact member names+sizes, prefix equals full prior exact SHA first12"
    },
    {
      "archive": "H3-Mid-0.zip",
      "member": "6e5153731b25/H3-U4-True-Perfect-1037-Native-Historical-Remaining-Nine-Roots-134-Canonical-Originals-Dec27.tar.xz",
      "uncompressed_bytes": 4303540,
      "compressed_bytes": 4304850,
      "expected_sha256": "6e5153731b256eb16f0882a770f566cc232ad84852460ff6e5a12ca9f48b5dc2",
      "actual_remote_member_readback": false
    }
  ],
  "physical_raw_count": 347,
  "status": "Only part06 (two exact core/seat raw definitions) and exact stock134 archive (Coverage.olean). Original outer wrapper SHA retained but only selected full inner SHA claimed upon retrieval."
}
LOCATOR_EOF
cat > common-exact-git-pins.json <<'COMMON_PIN_EOF'
{
  "repo": "miracleyacchi-lab/open-math-research",
  "commit": "a38138f31a2ed39821d378e8a4f8690391c6044b",
  "dir": "friedland/h3/recovery-20261228",
  "archives": {
    "H3_Common64_1.tar.zst": {
      "archive_sha256": "7cc95b891126decadffb2a944f3cb3e5fd9689f49103bd21790e9964da78f1e7",
      "total_bytes": 412464593,
      "parts": [
        {
          "name": "H3_Common64_1.tar.zst.part000",
          "size": 8000000,
          "git_blob_sha1": "b5245377f24cce6d4a52b3afa037e283498d7135"
        },
        {
          "name": "H3_Common64_1.tar.zst.part001",
          "size": 8000000,
          "git_blob_sha1": "3e4623918db0c3f75bf25d04b1fbbd16a7b05dc8"
        },
        {
          "name": "H3_Common64_1.tar.zst.part002",
          "size": 8000000,
          "git_blob_sha1": "f0da08e54075c473384218dbba0e06b261375ab2"
        },
        {
          "name": "H3_Common64_1.tar.zst.part003",
          "size": 8000000,
          "git_blob_sha1": "978025c60cf113c28d3d31bbcca5e440f780ec1e"
        },
        {
          "name": "H3_Common64_1.tar.zst.part004",
          "size": 8000000,
          "git_blob_sha1": "80efb19e3ac0eacc5bf831fb2da15b7bfafee5e3"
        },
        {
          "name": "H3_Common64_1.tar.zst.part005",
          "size": 8000000,
          "git_blob_sha1": "2c290103a2dc6d9d6c206cc4d01cb59a6288c105"
        },
        {
          "name": "H3_Common64_1.tar.zst.part006",
          "size": 8000000,
          "git_blob_sha1": "b39d5566c4eaa4ad8a7ad2f3f091e76e1cb27de0"
        },
        {
          "name": "H3_Common64_1.tar.zst.part007",
          "size": 8000000,
          "git_blob_sha1": "4745c8eb12c5adab598f9596158db6a40228f7aa"
        },
        {
          "name": "H3_Common64_1.tar.zst.part008",
          "size": 8000000,
          "git_blob_sha1": "41ce5f04684391e738ab5edbfaf29c4f55518ffe"
        },
        {
          "name": "H3_Common64_1.tar.zst.part009",
          "size": 8000000,
          "git_blob_sha1": "024cd5a3ef0688e68cea5326efbb58f91c574282"
        },
        {
          "name": "H3_Common64_1.tar.zst.part010",
          "size": 8000000,
          "git_blob_sha1": "9776438b8fe6ec62bc4b7fbc09b1ebd4752f728b"
        },
        {
          "name": "H3_Common64_1.tar.zst.part011",
          "size": 8000000,
          "git_blob_sha1": "327df64c5ee7dcad3dc7f5a845a4b851f71940ab"
        },
        {
          "name": "H3_Common64_1.tar.zst.part012",
          "size": 8000000,
          "git_blob_sha1": "be239e7ef8cfc631da2ec338ed0b9b24ddb2691e"
        },
        {
          "name": "H3_Common64_1.tar.zst.part013",
          "size": 8000000,
          "git_blob_sha1": "13b012d080079e26c61eb40e95ff1821b6991c65"
        },
        {
          "name": "H3_Common64_1.tar.zst.part014",
          "size": 8000000,
          "git_blob_sha1": "9493fab2b1b9b2708cc324ab50da20bdaf981b6a"
        },
        {
          "name": "H3_Common64_1.tar.zst.part015",
          "size": 8000000,
          "git_blob_sha1": "20fc28bf84ac3c7f0215e890a3de5bdd145c72eb"
        },
        {
          "name": "H3_Common64_1.tar.zst.part016",
          "size": 8000000,
          "git_blob_sha1": "7beb0228ce6680c918bf4a3db143b32497b5cde3"
        },
        {
          "name": "H3_Common64_1.tar.zst.part017",
          "size": 8000000,
          "git_blob_sha1": "218b3dea5de2fb50061076836245b8563ad5681b"
        },
        {
          "name": "H3_Common64_1.tar.zst.part018",
          "size": 8000000,
          "git_blob_sha1": "ddf5d17eda2fc71bf89bf2d2efc9547f786fa95d"
        },
        {
          "name": "H3_Common64_1.tar.zst.part019",
          "size": 8000000,
          "git_blob_sha1": "36794db5d087a0b9cf8bc2d3cbdfee9ccc0b49c5"
        },
        {
          "name": "H3_Common64_1.tar.zst.part020",
          "size": 8000000,
          "git_blob_sha1": "bf48f902b94b52a6a0e2cb369e5de24fc3c95d5e"
        },
        {
          "name": "H3_Common64_1.tar.zst.part021",
          "size": 8000000,
          "git_blob_sha1": "f055ed5465c3b89549239ff2b85f83a5e45e750d"
        },
        {
          "name": "H3_Common64_1.tar.zst.part022",
          "size": 8000000,
          "git_blob_sha1": "6285f646631d0837defe47a01faec8f185d67ac0"
        },
        {
          "name": "H3_Common64_1.tar.zst.part023",
          "size": 8000000,
          "git_blob_sha1": "39ec225b54e5f26e622046bf02a0f90f4e8173b7"
        },
        {
          "name": "H3_Common64_1.tar.zst.part024",
          "size": 8000000,
          "git_blob_sha1": "550ceac8fc98487479439d9f6a7fc07598f41e28"
        },
        {
          "name": "H3_Common64_1.tar.zst.part025",
          "size": 8000000,
          "git_blob_sha1": "2b4287c16990bec946d5013e208512c38742b736"
        },
        {
          "name": "H3_Common64_1.tar.zst.part026",
          "size": 8000000,
          "git_blob_sha1": "c017be0406997fdacdfa1abea4a097097cc7a448"
        },
        {
          "name": "H3_Common64_1.tar.zst.part027",
          "size": 8000000,
          "git_blob_sha1": "2916a7eff710aa3e5dcf7356d58a2e48dbcc1f23"
        },
        {
          "name": "H3_Common64_1.tar.zst.part028",
          "size": 8000000,
          "git_blob_sha1": "f419d3644562e35cd9a3fdb389d0bcfb05dc1b75"
        },
        {
          "name": "H3_Common64_1.tar.zst.part029",
          "size": 8000000,
          "git_blob_sha1": "c912f7f12ddc1cc01da07ce2ee965b5dc4147251"
        },
        {
          "name": "H3_Common64_1.tar.zst.part030",
          "size": 8000000,
          "git_blob_sha1": "7b797adcea568b53c81ffb0cb536d35123fa67ef"
        },
        {
          "name": "H3_Common64_1.tar.zst.part031",
          "size": 8000000,
          "git_blob_sha1": "41fcae8f13aba9636042bab6ba4ee35b2f81babb"
        },
        {
          "name": "H3_Common64_1.tar.zst.part032",
          "size": 8000000,
          "git_blob_sha1": "246b6658ae21f64abd4031165194607765f864d2"
        },
        {
          "name": "H3_Common64_1.tar.zst.part033",
          "size": 8000000,
          "git_blob_sha1": "7d88bd48070aeb058ca2ed66663f63f087d8d793"
        },
        {
          "name": "H3_Common64_1.tar.zst.part034",
          "size": 8000000,
          "git_blob_sha1": "b7374c452aae5af3fb11abe0cd9ab5dc05909ae3"
        },
        {
          "name": "H3_Common64_1.tar.zst.part035",
          "size": 8000000,
          "git_blob_sha1": "0c1fb6daee5060a0ddebe36b30702babda7d671a"
        },
        {
          "name": "H3_Common64_1.tar.zst.part036",
          "size": 8000000,
          "git_blob_sha1": "e196b10120afd07ae7df3151fbbb0ec95fcc0c71"
        },
        {
          "name": "H3_Common64_1.tar.zst.part037",
          "size": 8000000,
          "git_blob_sha1": "3ba20b710f39791422c9c01e4bb2257c7bf45a95"
        },
        {
          "name": "H3_Common64_1.tar.zst.part038",
          "size": 8000000,
          "git_blob_sha1": "9765e605b27eb18187c2f98df1ca8c6fe8f2dc92"
        },
        {
          "name": "H3_Common64_1.tar.zst.part039",
          "size": 8000000,
          "git_blob_sha1": "55eca6117c38e3748b1d50c0c707d8eb183563cd"
        },
        {
          "name": "H3_Common64_1.tar.zst.part040",
          "size": 8000000,
          "git_blob_sha1": "69dad1265cc3c37a4d0a53b65bfbc57eb7eb4f88"
        },
        {
          "name": "H3_Common64_1.tar.zst.part041",
          "size": 8000000,
          "git_blob_sha1": "1b4c54f5693b404271b459394fbf42b684189c31"
        },
        {
          "name": "H3_Common64_1.tar.zst.part042",
          "size": 8000000,
          "git_blob_sha1": "bd9653b65cc49ad3ed6b2d6fe5fbe904e142ffb1"
        },
        {
          "name": "H3_Common64_1.tar.zst.part043",
          "size": 8000000,
          "git_blob_sha1": "aa26ae6886d787b8423f682a6389113a0b4f2f16"
        },
        {
          "name": "H3_Common64_1.tar.zst.part044",
          "size": 8000000,
          "git_blob_sha1": "1fbafd761d7dacadc523bb8afcfc875b329f5a3d"
        },
        {
          "name": "H3_Common64_1.tar.zst.part045",
          "size": 8000000,
          "git_blob_sha1": "a5ae0d3de6e053c6168308535e0893c9a99e6998"
        },
        {
          "name": "H3_Common64_1.tar.zst.part046",
          "size": 8000000,
          "git_blob_sha1": "509a466750c1998a93be8f2b9af48d45a31fc485"
        },
        {
          "name": "H3_Common64_1.tar.zst.part047",
          "size": 8000000,
          "git_blob_sha1": "c81744dced2ef6d835fac4dc48c46206fd867646"
        },
        {
          "name": "H3_Common64_1.tar.zst.part048",
          "size": 8000000,
          "git_blob_sha1": "36db00ee5865724a38d9fb1eb3cf6f4d54bae881"
        },
        {
          "name": "H3_Common64_1.tar.zst.part049",
          "size": 8000000,
          "git_blob_sha1": "d6a12ff99795c0ee034bf8291cdd8148c06b7f32"
        },
        {
          "name": "H3_Common64_1.tar.zst.part050",
          "size": 8000000,
          "git_blob_sha1": "ad328b632bfddd4684a999b5f644b8a91070f9ee"
        },
        {
          "name": "H3_Common64_1.tar.zst.part051",
          "size": 4464593,
          "git_blob_sha1": "120d1f11e61664e5c0768a7db6361b6541ff142d"
        }
      ]
    },
    "H3_Common64_2.tar.zst": {
      "archive_sha256": "39834aaae3090f0075944076e459e0df50095634846e166fddbeb3439cb50f8c",
      "total_bytes": 399021394,
      "parts": [
        {
          "name": "H3_Common64_2.tar.zst.part000",
          "size": 8000000,
          "git_blob_sha1": "48197800af29e79309fbe8a05bbf099b49319ade"
        },
        {
          "name": "H3_Common64_2.tar.zst.part001",
          "size": 8000000,
          "git_blob_sha1": "55d44fdbb6ba2f571eb77fb647ab59bb90158421"
        },
        {
          "name": "H3_Common64_2.tar.zst.part002",
          "size": 8000000,
          "git_blob_sha1": "9abc70fd60d3f9444b47c140368f424e08c4f528"
        },
        {
          "name": "H3_Common64_2.tar.zst.part003",
          "size": 8000000,
          "git_blob_sha1": "50deeae5557621d8388c5f5d3a6593a14aff7d1d"
        },
        {
          "name": "H3_Common64_2.tar.zst.part004",
          "size": 8000000,
          "git_blob_sha1": "c233463335e500c9d096344d1d01fbc5ec6948cf"
        },
        {
          "name": "H3_Common64_2.tar.zst.part005",
          "size": 8000000,
          "git_blob_sha1": "1dbc6826231024d04515fdc5b52b1dd7736a5ff2"
        },
        {
          "name": "H3_Common64_2.tar.zst.part006",
          "size": 8000000,
          "git_blob_sha1": "75bbb0eae946d868aa3557b0561805f5e53b367f"
        },
        {
          "name": "H3_Common64_2.tar.zst.part007",
          "size": 8000000,
          "git_blob_sha1": "547d63156b501ce29d0154ef922113f667016770"
        },
        {
          "name": "H3_Common64_2.tar.zst.part008",
          "size": 8000000,
          "git_blob_sha1": "1c2a74bf4e3d91f2890a58d1d21f86fd92c90cbe"
        },
        {
          "name": "H3_Common64_2.tar.zst.part009",
          "size": 8000000,
          "git_blob_sha1": "637d79f18a66b5596d75bd1157b6285a619705b7"
        },
        {
          "name": "H3_Common64_2.tar.zst.part010",
          "size": 8000000,
          "git_blob_sha1": "00bcdbc169c1d031bdfe29e2c416b91d50146851"
        },
        {
          "name": "H3_Common64_2.tar.zst.part011",
          "size": 8000000,
          "git_blob_sha1": "861c91ca0d7c84b33579ef6f4fa4dcd67615b62d"
        },
        {
          "name": "H3_Common64_2.tar.zst.part012",
          "size": 8000000,
          "git_blob_sha1": "d00cbc3580df4f70adeaed15061f15436e2b5bfa"
        },
        {
          "name": "H3_Common64_2.tar.zst.part013",
          "size": 8000000,
          "git_blob_sha1": "47d41fd56382b36ceb2d6401a274c39bd36852d0"
        },
        {
          "name": "H3_Common64_2.tar.zst.part014",
          "size": 8000000,
          "git_blob_sha1": "3ce5579fa0d673f0bd59262b0cf77d579f377b3b"
        },
        {
          "name": "H3_Common64_2.tar.zst.part015",
          "size": 8000000,
          "git_blob_sha1": "01d372941bfb20e25dfa4d0b4f1950d1e14d8ca6"
        },
        {
          "name": "H3_Common64_2.tar.zst.part016",
          "size": 8000000,
          "git_blob_sha1": "c3890d82675c951bb04cd6375f9b7262f725663e"
        },
        {
          "name": "H3_Common64_2.tar.zst.part017",
          "size": 8000000,
          "git_blob_sha1": "6ba957973077a6b1c8225f906cbd5838ea633d69"
        },
        {
          "name": "H3_Common64_2.tar.zst.part018",
          "size": 8000000,
          "git_blob_sha1": "34cb0dc2622d634581f729ec1dcf7fd8052ba811"
        },
        {
          "name": "H3_Common64_2.tar.zst.part019",
          "size": 8000000,
          "git_blob_sha1": "5d35350900fa81c21197e88a8edeaaf21eeb8d35"
        },
        {
          "name": "H3_Common64_2.tar.zst.part020",
          "size": 8000000,
          "git_blob_sha1": "bec6f08013cc4fa87351a3614e739cab22dca8e8"
        },
        {
          "name": "H3_Common64_2.tar.zst.part021",
          "size": 8000000,
          "git_blob_sha1": "ae400bf3355c99692b79f6286da17a330faf70f0"
        },
        {
          "name": "H3_Common64_2.tar.zst.part022",
          "size": 8000000,
          "git_blob_sha1": "a7641bc99bbd1f59cab59c7b2bbd4dfd6a19f939"
        },
        {
          "name": "H3_Common64_2.tar.zst.part023",
          "size": 8000000,
          "git_blob_sha1": "e0decd97864ea823f13019f16c65315496d1556d"
        },
        {
          "name": "H3_Common64_2.tar.zst.part024",
          "size": 8000000,
          "git_blob_sha1": "8143406bfdf93a8dce190ca56d699945df2aa017"
        },
        {
          "name": "H3_Common64_2.tar.zst.part025",
          "size": 8000000,
          "git_blob_sha1": "9adf7823cb4a2c582b05f1478ef4009b12960574"
        },
        {
          "name": "H3_Common64_2.tar.zst.part026",
          "size": 8000000,
          "git_blob_sha1": "203981b0bc87ae57c7e8cc06ca2836002b7dce23"
        },
        {
          "name": "H3_Common64_2.tar.zst.part027",
          "size": 8000000,
          "git_blob_sha1": "2b8ab5cfdec1a4a356d7b8b72dd556c74f30fca9"
        },
        {
          "name": "H3_Common64_2.tar.zst.part028",
          "size": 8000000,
          "git_blob_sha1": "cc92b7896754c75e14d5e26694713a96c761aa8d"
        },
        {
          "name": "H3_Common64_2.tar.zst.part029",
          "size": 8000000,
          "git_blob_sha1": "29529023260b4d3762fbfe58a9208970cdd5a332"
        },
        {
          "name": "H3_Common64_2.tar.zst.part030",
          "size": 8000000,
          "git_blob_sha1": "c1433f4dd6a2057448cc655480a3a817d943052e"
        },
        {
          "name": "H3_Common64_2.tar.zst.part031",
          "size": 8000000,
          "git_blob_sha1": "75725eef359a90240abbd44119d1b2b883767bde"
        },
        {
          "name": "H3_Common64_2.tar.zst.part032",
          "size": 8000000,
          "git_blob_sha1": "06d1e270958ddf3952933c84d116c840639a61b6"
        },
        {
          "name": "H3_Common64_2.tar.zst.part033",
          "size": 8000000,
          "git_blob_sha1": "1a45be66a54b4cfeadd562343112f22143688e94"
        },
        {
          "name": "H3_Common64_2.tar.zst.part034",
          "size": 8000000,
          "git_blob_sha1": "6b4ef839bc2469dfa50496581da7a0761f9ff4f7"
        },
        {
          "name": "H3_Common64_2.tar.zst.part035",
          "size": 8000000,
          "git_blob_sha1": "109f7aa0d70d6b561d74fb87bff21ecea2c9bc6b"
        },
        {
          "name": "H3_Common64_2.tar.zst.part036",
          "size": 8000000,
          "git_blob_sha1": "a1d5e857f72c7b9c825334ec15db61e5e9bb1dd9"
        },
        {
          "name": "H3_Common64_2.tar.zst.part037",
          "size": 8000000,
          "git_blob_sha1": "f47f27f76481faa0e575077a19ec9dff45625764"
        },
        {
          "name": "H3_Common64_2.tar.zst.part038",
          "size": 8000000,
          "git_blob_sha1": "884c12cebfd6ddc1dabe94023ca335604976241f"
        },
        {
          "name": "H3_Common64_2.tar.zst.part039",
          "size": 8000000,
          "git_blob_sha1": "cc3554185b1bf5e8a8fd6bf4065cee1b8086f70e"
        },
        {
          "name": "H3_Common64_2.tar.zst.part040",
          "size": 8000000,
          "git_blob_sha1": "41d2978eedda6c9699925fa36fd2c7187c27bce8"
        },
        {
          "name": "H3_Common64_2.tar.zst.part041",
          "size": 8000000,
          "git_blob_sha1": "30b7dba1a18fa4e9e5e603d03183d4cf8e2a427d"
        },
        {
          "name": "H3_Common64_2.tar.zst.part042",
          "size": 8000000,
          "git_blob_sha1": "b0470c992ea1e51ffc131d212356376e2eabf598"
        },
        {
          "name": "H3_Common64_2.tar.zst.part043",
          "size": 8000000,
          "git_blob_sha1": "30f405ac4c73632edb55db219f5fdcbee20518aa"
        },
        {
          "name": "H3_Common64_2.tar.zst.part044",
          "size": 8000000,
          "git_blob_sha1": "a9bf9c62de7cc965380c9e3946517b8c7e70a70b"
        },
        {
          "name": "H3_Common64_2.tar.zst.part045",
          "size": 8000000,
          "git_blob_sha1": "42a466f45f68cf83c40843fd38854b59d7772d06"
        },
        {
          "name": "H3_Common64_2.tar.zst.part046",
          "size": 8000000,
          "git_blob_sha1": "a7095b8c3f682b97b11da5e23081dc8dd0d3433d"
        },
        {
          "name": "H3_Common64_2.tar.zst.part047",
          "size": 8000000,
          "git_blob_sha1": "1e0fe19046c967a23f955001d3f1e92fe5b8f4a8"
        },
        {
          "name": "H3_Common64_2.tar.zst.part048",
          "size": 8000000,
          "git_blob_sha1": "14ff56604a83e5e2025c992e82e9acd991ccd5ec"
        },
        {
          "name": "H3_Common64_2.tar.zst.part049",
          "size": 7021394,
          "git_blob_sha1": "4a35d704c6e056636978e4ae220db40abb21f96e"
        }
      ]
    }
  },
  "objects": [
    {
      "archive": "H3_Common64_1.tar.zst",
      "name": "Target.olean",
      "member": "H3Work/finish/M193/Target.olean",
      "bytes": 93520,
      "sha256": "cd8f49b7c670720a7ada739bb769c6f6ddec1083e559914d3f3ca3e7abc73a12"
    },
    {
      "archive": "H3_Common64_1.tar.zst",
      "name": "EarlyBalancedOwners100.olean",
      "member": "H3Work/finish/M193/EarlyBalancedOwners100.olean",
      "bytes": 429984,
      "sha256": "c31da60e0ed4e92021de68cc658717daaaf692ae16e73ab2b368198b374b4c24"
    },
    {
      "archive": "H3_Common64_1.tar.zst",
      "name": "U6OriginalSignedFiniteArray738.olean",
      "member": "H3Work/finish/M193/U6OriginalSignedFiniteArray738.olean",
      "bytes": 590200,
      "sha256": "e4d109b2cf784f1236b0c8b671e229494f45d64d8f3ee0b708e5beb9574bb443"
    },
    {
      "archive": "H3_Common64_2.tar.zst",
      "name": "ActualFourRecipientInterval738.olean",
      "member": "H3Work/finish/M193/ActualFourRecipientInterval738.olean",
      "bytes": 534176,
      "sha256": "a9d1e9ce45f5e21dbc27d4409470a3529ed9eb40b6c0b49db5d3eafb2ffe7f49"
    },
    {
      "archive": "H3_Common64_2.tar.zst",
      "name": "ActualU6SmallDOriginalReceiver738.olean",
      "member": "H3Work/finish/M193/ActualU6SmallDOriginalReceiver738.olean",
      "bytes": 1130896,
      "sha256": "db01692348ceb3e7b5b9ca52711e143fc19ecd92fce19b4b1146a683c4819931"
    },
    {
      "archive": "H3_Common64_2.tar.zst",
      "name": "OriginalSignedArrayCastBridge738.olean",
      "member": "H3Work/finish/M193/OriginalSignedArrayCastBridge738.olean",
      "bytes": 173488,
      "sha256": "b585c9ebd6fbd9b39e08a265acaca53734a1089a9d0ddc964e5de1d0d55170e9"
    },
    {
      "archive": "H3_Common64_2.tar.zst",
      "name": "RecoveredOriginalFiniteCyclicRuler738.olean",
      "member": "H3Work/finish/M193/RecoveredOriginalFiniteCyclicRuler738.olean",
      "bytes": 121712,
      "sha256": "08f3ca63965dd3653f367017aa92135d35ccb299bb56aad34210293efd23e47d"
    }
  ],
  "note": "Header direct U6 extra originals only conditional metadata-missing fallback. No research theorem import or full raw extraction."
}
COMMON_PIN_EOF
cat > restore-common.py <<'COMMON_EOF'
#!/usr/bin/env python3
"""Restore only named exact original Common64 members from immutable public Git.
Entire compressed archive SHA is verified; all other raw members are skipped."""
import sys,urllib.request,hashlib,json,pathlib as P,concurrent.futures,subprocess,tarfile,shutil
P=P.Path
cfg=json.load(open('common-exact-git-pins.json')); base='https://raw.githubusercontent.com/'+cfg['repo']+'/'+cfg['commit']+'/'+cfg['dir']+'/'
if sys.argv[1:] not in [['primary'],['fallback']]:raise SystemExit('explicit primary or missing-constant fallback only')
which='H3_Common64_1.tar.zst' if sys.argv[1]=='primary' else 'H3_Common64_2.tar.zst'
spec=cfg['archives'][which]; objects={x['member']:x for x in cfg['objects']if x['archive']==which}
dest=P('selected-raw'); partsdir=P('staged-parts-'+sys.argv[1]);partsdir.mkdir(exist_ok=False)
def fetch(x):
 req=urllib.request.Request(base+x['name'],headers={'User-Agent':'H3-exact-original-raw-proof-verification'})
 with urllib.request.urlopen(req,timeout=90)as r:
  assert r.status==200
  b=r.read(x['size']+1)
 assert len(b)==x['size']
 assert hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==x['git_blob_sha1']
 p=partsdir/x['name'];p.write_bytes(b);return p
with concurrent.futures.ThreadPoolExecutor(max_workers=6)as ex:files=list(ex.map(fetch,spec['parts']))
h=hashlib.sha256();size=0;arc=P(which)
with arc.open('xb')as out:
 for p in files:
  with p.open('rb')as f:
   while b:=f.read(1024*1024):out.write(b);h.update(b);size+=len(b)
assert size==spec['total_bytes'] and h.hexdigest()==spec['archive_sha256']
print('VERIFIED_FULL_ORIGINAL_COMMON_ARCHIVE',which,size,h.hexdigest(),flush=True)
shutil.rmtree(partsdir)
got=set();proc=subprocess.Popen(['zstd','-dc',str(arc)],stdout=subprocess.PIPE)
with tarfile.open(fileobj=proc.stdout,mode='r|',bufsize=262144)as t:
 for ent in t:
  if ent.name not in objects:continue
  x=objects[ent.name];assert ent.isfile() and ent.size==x['bytes'] and ent.name not in got
  f=t.extractfile(ent);hh=hashlib.sha256();s=0;q=dest/x['name']
  with q.open('xb')as out:
   while b:=f.read(524288):out.write(b);hh.update(b);s+=len(b)
  assert s==x['bytes'] and hh.hexdigest()==x['sha256']
  got.add(ent.name);print('VERIFIED_EXACT_ORIGINAL_RAW',ent.name,s,hh.hexdigest(),flush=True)
assert proc.wait()==0 and got==set(objects)
arc.unlink()
print('SELECTED_ORIGINAL_COMMON_RAW_COUNT',len(got),flush=True)
COMMON_EOF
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
printf '%s  %s\n' 5a3dff2c15b14acda4820084b84e60b2610a1cd54777e00e29359b641d305577 "$GEN.lean" 3b15620693bb2d59854841b8967b61aa01078e4cf8b8b72106b64722bd710b5d "$M.lean" abac6b260915b467d28feebf2c6d07ae82dae034d23905d67038398e2f662b78 Audit.lean 4425711daaf17ab3d89382df193853bd88339b9c5ceb07ccf468e159e0b7957a audit-decls.txt b2687d3c6825faacfab73068a27609df2bec964e5e05fee957b32cc3db3db8c0 restore-nested.py 326fdf2371a80cced13e2bc9cc83a0bb6895033c0ddf1eda94d5ac60977db723 v395-544-exact-git-nested-provider-metadata.json 3c9d9925827484fd249f50d0b153758add5d6de5d4d8b26bb5e878f8a9752085 common-exact-git-pins.json 93fcbb2b4f2e80005013b3d4f6ce2d043c13af54e8fb225aae7f1e23518fc46b restore-common.py c9300f6c697f2d567cbeb6cd90a4712bdb2122470694fbc2107492137c5a582b accepted-pure-fin-scalar-parents.json c8c59753e18cc3ef7017291edf59cfe8feafcbe8d0ee29880819749c02a661e4 fetch-accepted-parents.py | sha256sum -c - |tee input-check.log
printf '%s  %s\n' 47fb7efb5ddd55304171f898d7f17937b0a84f951a88f635bdf42fe56394e087 AuditSelected.lean 2734159ed359094c93bda6215740dfa384fc08c26675635205c4eabb46701bbc selected-audit-decls.txt | sha256sum -c - |tee -a input-check.log
# Strict frontend for the new generator before any large transfer. The
# selected declarations themselves are checked later via explicit doCheck=true.
timeout 45 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$GEN.olean" "$GEN.lean" 2>&1 | tee generator-strict-frontend.log
test -s "$GEN.olean"
timeout 120 python3 fetch-accepted-parents.py | tee accepted-parents.log
# Retrieve only two actual original core-definition donor raw modules from
# the pinned part06 inner archive, and Coverage from the small stock134 archive.
timeout 180 python3 restore-nested.py --actual-remote-recover | tee nested-selected-archives.log
mkdir selected-raw
(
 cd selected-raw
 tar --zstd -xf ../nested-v395-544-recovered/H3-Reset-v395-75504-Official-Only-Remaining544-20261227-part06of07.tar.zst U5OnlyActualFiveThroughEightOriginalGridProofOnOfficialParentDec26.olean U5CanonicalSelectedNaturalLowDegreesAndAllOwnerTinyGridDec26.olean
 tar -xOf ../nested-v395-544-recovered/H3-U4-True-Perfect-1037-Native-Historical-Remaining-Nine-Roots-134-Canonical-Originals-Dec27.tar.xz parents/Coverage.olean > Coverage.olean
 printf '%s  %s\n' 8b13f0643700029e1b2d8c2064fd5f58555a99dbcb02d38741bb18dfb602c1bd U5OnlyActualFiveThroughEightOriginalGridProofOnOfficialParentDec26.olean bf2dfb7550ad0bec356fc4097e6b9e12e444ff55de17188d36ee5cca426d49e7 U5CanonicalSelectedNaturalLowDegreesAndAllOwnerTinyGridDec26.olean 1934c9ab8dcd0b4fa7c88afd2a62e5d1e4cef8ecc0598c2abd399ef13410445c Coverage.olean | sha256sum -c -
 test "$(stat -c %s U5OnlyActualFiveThroughEightOriginalGridProofOnOfficialParentDec26.olean)" = "7824624"
 test "$(stat -c %s U5CanonicalSelectedNaturalLowDegreesAndAllOwnerTinyGridDec26.olean)" = "5735528"
) | tee nested-selected-raw.log
# fixed Mathlib cache, only the two direct standard imports plus authentic proof facets
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(
 cd mathlib
 printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c -
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH)
test -n "$LP"
export H3_PINNED_CORE_LEAN_PATH="$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$W:$H3_PINNED_CORE_LEAN_PATH"
export LEAN_KERNEL_PATH="$LEAN_PATH"
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$CAPSULE_COMMIT/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/FBFC-Core-Floor-Div-702-new-proof-facets-pins-dec28.tsv.gz.b64.txt" -o new-proof-facets.tsv.gz.b64
base64 -d new-proof-facets.tsv.gz.b64 > new-proof-facets.tsv.gz
printf '%s  %s\n' 8903f2f64f1126d09fa1fbace98ad6a4c344e8fc6be2e8d3b71468cd3fb1e3ff new-proof-facets.tsv.gz | sha256sum -c -
gzip -dc new-proof-facets.tsv.gz > new-proof-facets.tsv
printf '%s  %s\n' 4a4a43844b937692f2332b7f458f0abf5259faa1e76af56413a99da7e21ec012 new-proof-facets.tsv 15c873e0047f587a59d2fd93e096fb26535d8fd02c13e8cd268113975f3c62d5 fin-accepted-proof-facets.tsv |sha256sum -c -
python3 - <<'PY' | tee mathlib-raw-facet-check.log
from pathlib import Path
import hashlib,os
a=Path('fin-accepted-proof-facets.tsv').read_text().splitlines();b=Path('new-proof-facets.tsv').read_text().splitlines()
assert len(a)==1692 and len(b)==702 and not set(a)&set(b)
def order(line):
 name=line.split('\t')[2];m,s=name.split('.olean',1);return (m.replace('/','.'),{'':0,'.private':1,'.server':2}[s])
rows=sorted(a+b,key=order);data=('\n'.join(rows)+'\n').encode()
assert hashlib.sha256(data).hexdigest()=='3fea19dce7a7239209c397669c2293bdcbd834950d6b6f15fbd1ff62db1819c0'
Path('complete-2394-proof-facets-pins.tsv').write_bytes(data)
paths=[Path(x) for x in os.environ['H3_PINNED_CORE_LEAN_PATH'].split(':')];total=0
for row in rows:
 sha,size,name=row.split('\t'); p=next((x/name for x in paths if (x/name).is_file()),None)
 assert p is not None,(name,'MISSING PINNED MATHLIB FACET')
 bb=p.read_bytes(); assert len(bb)==int(size) and hashlib.sha256(bb).hexdigest()==sha,name
 total+=len(bb)
assert total==529428728 and len(rows)==2394
print('fixed_standard_proof_facets_2394_of_2394; 798 raw/private/server triples; exact_bytes='+str(total))
PY
# Common64_1 raw only named Target, BalancedOwners, original signed arrays.
timeout 330 python3 restore-common.py primary | tee common-primary.log
find selected-raw -maxdepth 1 -type f -name '*.olean' | sort > providers-primary.txt
if /usr/bin/time -f 'generator_primary_elapsed_s=%e peak_rss_kib=%M exit=%x' -o generator-primary.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$GEN.lean" providers-primary.txt "$SEL" "$SEL.olean" > generator-primary.log 2>&1; then
 cp generator-primary.log generator-final.log
 printf 'fallback=false\n' > fallback.log
else
 cat generator-primary.log
 # Distinct fallback only after actual missing-constant scan, never OOM/linter/kernel failure.
 grep -F 'MISSING_EXACT_ORIGINAL_DEPS' generator-primary.log
 if grep -F 'EXACT_TYPE_BODY_LEVELS_DOCHECK_TRUE' generator-primary.log; then exit 7; fi
 test ! -e "$SEL.olean"
 printf 'fallback=true because actual missing original constants; no prior kernel declaration checked\n' > fallback.log
 timeout 330 python3 restore-common.py fallback | tee common-fallback.log
 find selected-raw -maxdepth 1 -type f -name '*.olean' | sort > providers-fallback.txt
 /usr/bin/time -f 'generator_fallback_elapsed_s=%e peak_rss_kib=%M exit=%x' -o generator-fallback.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$GEN.lean" providers-fallback.txt "$SEL" "$SEL.olean" 2>&1 | tee generator-final.log
fi
test -s "$SEL.olean"
grep -F 'EXACT_ORIGINAL_DEFINITIONS_DOCHECK_TRUE' generator-final.log
/usr/bin/time -f 'selected_original_K_s=%e peak_rss_kib=%M exit=%x' -o selected-kernel.metrics timeout 75 leanchecker -v "$SEL" 2>&1 |tee selected-kernel.log
grep -Fx "replaying $SEL" selected-kernel.log
# Return the exact selected original definitions immediately, independently
# of the subsequent new theorem frontend. Original root types and axiom audit
# are checked explicitly while only this selected module is imported.
/usr/bin/time -f 'selected_named_type_axioms_s=%e peak_rss_kib=%M exit=%x' -o selected-type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false AuditSelected.lean 2>&1 |tee selected-type-axioms.log
python3 - <<'PY' |tee selected-axioms-verified.log
import re
from pathlib import Path
names=Path('selected-audit-decls.txt').read_text().splitlines();out=Path('selected-type-axioms.log').read_text()
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert len(names)==8 and sorted(n for n,_ in rows)==sorted(names),rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows),rows
assert 'sorryAx' not in out and 'error:' not in out
print('selected_original_named_types_and_axioms=8/8; standard3_only; original_values_checked_by_generator')
PY
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' selected-type-axioms.log selected-kernel.log; then exit 8; fi
printf 'CI_FBFC_selected_original_definitions=accepted; original_root_exact_types=8; explicit_doCheck_true; independent_K; std3; native_core_iff_not_yet_claimed; GridSpan_not_claimed; no_cut\n'|tee selected-acceptance.log
selfiles=("$GEN.lean" "$SEL.olean" AuditSelected.lean selected-audit-decls.txt generator-strict-frontend.log generator-primary.log generator-primary.metrics generator-final.log fallback.log selected-kernel.log selected-kernel.metrics selected-type-axioms.log selected-type.metrics selected-axioms-verified.log selected-acceptance.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log common-exact-git-pins.json restore-common.py common-primary.log v395-544-exact-git-nested-provider-metadata.json restore-nested.py nested-selected-archives.log nested-selected-raw.log providers-primary.txt complete-2394-proof-facets-pins.tsv mathlib-raw-facet-check.log)
if test -f common-fallback.log; then selfiles+=(common-fallback.log providers-fallback.txt generator-fallback.metrics); fi
sha256sum "${selfiles[@]}" > SHA256SUMS
sha256sum -c SHA256SUMS
SELARCH=H3-FBFC-Exact-Selected-Original-Core-Arithmetic-Definitions-DoCheck-And-Independent-K-Dec28.tar.xz
tar -cJf "$SELARCH" -- "${selfiles[@]}" SHA256SUMS
printf '%s  %s\n' "$(sha256sum "$SELARCH"|cut -d' ' -f1)" "$SELARCH" > selected-archive-pin.txt
emit_verified_return "$SELARCH" "$SELARCH"
# Actual native original core/seat predicates and same native owner finite flow.
 /usr/bin/time -f 'core_iff_strict_elapsed_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1 |tee strict.log
test -s "$M.olean"
 /usr/bin/time -f 'exact_original_type_axioms_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1 |tee type-axioms.log
python3 - <<'PY' |tee axioms-verified.log
import re
from pathlib import Path
names=Path('audit-decls.txt').read_text().splitlines();out=Path('type-axioms.log').read_text()
rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert sorted(n for n,_ in rows)==sorted(names),rows
assert all(not(set(a.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'})for _,a in rows),rows
assert 'sorryAx' not in out and 'error:' not in out
print('exact_selected_original_def_type_audits=8; exact_native_core_proof_types=4; standard3_only=true')
PY
/usr/bin/time -f 'native_core_independent_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 75 leanchecker -v "$M" 2>&1 |tee kernel.log
grep -Fx "replaying $M" kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log selected-kernel.log; then exit 5; fi
printf 'CI_FBFC_actual_original_core_numerical_iff=accepted; original_selected_definitions=doCheck_true_and_independent_K; actual_native_core_types=4; std3; real_gridspan=not_claimed; official_cut=not_claimed\n'|tee acceptance.log
files=("$GEN.lean" "$SEL.olean" "$M.lean" "$M.olean" Audit.lean audit-decls.txt generator-strict-frontend.log generator-primary.log generator-primary.metrics generator-final.log fallback.log selected-kernel.log selected-kernel.metrics selected-type-axioms.log selected-type.metrics selected-axioms-verified.log selected-acceptance.log AuditSelected.lean selected-audit-decls.txt selected-archive-pin.txt strict.log type-axioms.log kernel.log strict.metrics type.metrics kernel.metrics axioms-verified.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log acceptance.log accepted-pure-fin-scalar-parents.json fetch-accepted-parents.py accepted-parents.log common-exact-git-pins.json restore-common.py common-primary.log v395-544-exact-git-nested-provider-metadata.json restore-nested.py nested-selected-archives.log nested-selected-raw.log providers-primary.txt complete-2394-proof-facets-pins.tsv mathlib-raw-facet-check.log)
if test -f common-fallback.log; then files+=(common-fallback.log providers-fallback.txt generator-fallback.metrics); fi
sha256sum "${files[@]}" > SHA256SUMS
sha256sum -c SHA256SUMS
A=H3-FBFC-Actual-Original-Core-Exact-Definitions-Replayed-Numerical-Complete-Physical-Pay-Room-Remote-Verified-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS
emit_verified_return "$A" "$A"
