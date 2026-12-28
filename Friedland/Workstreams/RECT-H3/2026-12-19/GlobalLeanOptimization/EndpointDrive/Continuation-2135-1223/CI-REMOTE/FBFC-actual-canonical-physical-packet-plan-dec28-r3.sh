#!/usr/bin/env bash
# Exact all-owner physical packet plans using the accepted actual original
# canonical core/flow and old two original packet lemmas. Select only old
# needed exact proof terms, never import the old whole root.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'fbfc-canonical-physical-packet-plan-r3-dec28'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=U5GeneralPositiveOriginalPacketPlansOnExactExistingCoreOnlyDec28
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
  let imports:Array Import := #[{module:=`FBFCActualOriginalCoreDefinitionsSelectedDec28},{module:=`Mathlib.Algebra.BigOperators.Group.List.Basic},{module:=`Mathlib.Tactic.Ring}]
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
cat > extra-ring-proof-facets.tsv <<'RING_FACETS_EOF'
35ebb2c20f3e6537050e9c6df5a6ec899097a93b7dae8a5e2f36f436a88c47de	33264	Batteries/Classes/RatCast.olean
7cddf1aa696e0e77b6090ee223e3fd9d8b17b066886f5f4b8fb0aecbd7bc7493	3616	Batteries/Classes/RatCast.olean.private
0e892565ab9523d4081aadf178ac8acd332483eeef28c45afba81c9663b1a0d2	2408	Batteries/Classes/RatCast.olean.server
8acb45824b1fd47501b84694b561eb90da91bf14eb029523e5fb3ead02f2f222	71928	Mathlib/Algebra/Divisibility/Units.olean
9298224439e8e95fe5bd8e0473821e9337739936220d4eee4d918d781bc112db	140088	Mathlib/Algebra/Divisibility/Units.olean.private
323c8c20a895e37080e72962f0c67110a0b4d7420d4baae72ba735ad3ca3aa52	14864	Mathlib/Algebra/Divisibility/Units.olean.server
c81fdefd65ec6570dc5b8b82abe68b3276ddb9f88c51cf295dd2d878ecc259a8	535808	Mathlib/Algebra/Field/Basic.olean
7164f2ad9d07bd601fefbbbace0025dab9b23ef0698b22b623b25c86341d611c	265760	Mathlib/Algebra/Field/Basic.olean.private
5294c8f94aaa4cc211d072aa5312abb0601d1687c87ba5cbcee1fae0f02f0a39	16536	Mathlib/Algebra/Field/Basic.olean.server
be995768c5b691175d941dafe230f59793622d859cc61835a6dd6833cc478870	565912	Mathlib/Algebra/Field/Defs.olean
98a8b38399db97c8f3f5bce802cf2927591bfd6f3abd249c1e62b259f95196c2	66696	Mathlib/Algebra/Field/Defs.olean.private
5752220e3a0c3da617e969682313a3a42a825ac8de6f7e7b61ecb74f892948c5	20240	Mathlib/Algebra/Field/Defs.olean.server
eedcbb3d79ae31a54abcebd056b0c39310346fea7f0feb608bfa82a1c64fb3d0	81432	Mathlib/Algebra/Field/Rat.olean
72dca555cd90b756d05bc3803a42236d4631c0ab84b0e6030104165cbdd97b23	81400	Mathlib/Algebra/Field/Rat.olean.private
6db6414e49183e4e69a31b41a60158112aa5620651afca7a88009722ac4d7228	5696	Mathlib/Algebra/Field/Rat.olean.server
89311a9af9f86f7057efbd682f58ddc7eea3a1ab9075e9486b57c8f627ac1316	97000	Mathlib/Algebra/Group/Commute/Basic.olean
baf1504ae7542cc19d5646cfbec8847131b1f844d6d6c7e1250a1a55d6d1935a	83480	Mathlib/Algebra/Group/Commute/Basic.olean.private
42e7bc18b4100f0fb66e6a3187b1f36f9945978643681babfa0275bf8ea3df3a	11056	Mathlib/Algebra/Group/Commute/Basic.olean.server
fe7a079ce7221c58e23db86cc26d1b450bbaae9fa30195dde253dcba820049f6	177784	Mathlib/Algebra/Group/Invertible/Basic.olean
e800c660e6cf276d70499b9a1cac271a59ec6885f9cdde90fb9a38e1888023e8	90984	Mathlib/Algebra/Group/Invertible/Basic.olean.private
7d451a0ba61fd72c19d1445655089fd1a8836ca64f297f0b46ecd2810a90cca3	9008	Mathlib/Algebra/Group/Invertible/Basic.olean.server
6cb7903e0daac9510f4158361c10f9f190223f28e9aeb43c8cfa470a20d1b029	167352	Mathlib/Algebra/Group/Invertible/Defs.olean
82a5b9115256c6ead39f88c9ef89f20cc9db91332d6cc3c3cba0089d19f98c27	131656	Mathlib/Algebra/Group/Invertible/Defs.olean.private
d1a41dd80d37ff8924f2b6ff170d30f312aba673e504ef6c8d60206214ffca34	15904	Mathlib/Algebra/Group/Invertible/Defs.olean.server
dc06fe7cf337746bd366dc0ffae482e61c3441609485099f1c1a62e95c87ee7b	45408	Mathlib/Algebra/Group/Semiconj/Basic.olean
f27260aad31ff1a06f6fa8150d108ad86002d684b442b933451e1a8f75b6cbaa	68488	Mathlib/Algebra/Group/Semiconj/Basic.olean.private
c64fd925bf61c66701901fb0a02525531da97815db278ac4e4681be9e471b076	5224	Mathlib/Algebra/Group/Semiconj/Basic.olean.server
078560b34ca070a1511b8211d98630d59560f206af20fc77b9bed0b79baeabdb	279784	Mathlib/Algebra/Group/Units/Equiv.olean
7c3d6b7cbb6d8d7c263c2ec10f049a2f01bffd29a79bf7f978d2981409dec8ad	136768	Mathlib/Algebra/Group/Units/Equiv.olean.private
3ad1339acfee030be42bcc11a18987f858d9de7bc57c1c205aa938137b6d42b3	18704	Mathlib/Algebra/Group/Units/Equiv.olean.server
539f9d08ee9172ec816734db01bb9de8b0575f4714b0ed9c5dad58733c070c6a	289392	Mathlib/Algebra/Group/WithOne/Defs.olean
636a21f92a9c5c285cd3457b6369ec2ecb8e45109bc0def587ee70739b5ce58c	146432	Mathlib/Algebra/Group/WithOne/Defs.olean.private
746677e56d9540a6c43fd288c663448dbf6e61f99c655547d8ebab7772e17cd5	19944	Mathlib/Algebra/Group/WithOne/Defs.olean.server
bb998a3f290264ceffa07b53dccc14fcb010c080f4ed1b8655e76a71992e21d5	45840	Mathlib/Algebra/Group/WithOne/Map.olean
4fee20125668a86a9a7638eb35c2e2f4c824e86ced25d683c6925f963aaf60ee	27728	Mathlib/Algebra/Group/WithOne/Map.olean.private
ba285fccc2decbe7678984b525039bcd882a31681ba52d27c4e5dce4aef2c42b	6544	Mathlib/Algebra/Group/WithOne/Map.olean.server
2de3e5de51c4ba2e5d9db033bbe9b62fa1c84b5081e8ff5d0e781d236412d6b9	50944	Mathlib/Algebra/GroupWithZero/Divisibility.olean
c8cc981d8ca9ff2e32d2c13aed97d5a1b3ae49dc9b8c7916fdb870956e47d09a	199184	Mathlib/Algebra/GroupWithZero/Divisibility.olean.private
e526004074fa6e90f0b92de081debcdb01b87bf025d8efac36ccf155e46960ed	7832	Mathlib/Algebra/GroupWithZero/Divisibility.olean.server
069a4ca1004a506acb89066efd9b40e43ec0aa6bc48964e13b2a8c4a3532cbce	33640	Mathlib/Algebra/GroupWithZero/Equiv.olean
8db2079da26dbfc148358e78f42f303bb3562ae14dd6770a07867e4889d6e243	31440	Mathlib/Algebra/GroupWithZero/Equiv.olean.private
7f4e7e14f8b73c18ddf70f832764e1c519d75a2443ca170ec12b7fb41e9c8d0e	3216	Mathlib/Algebra/GroupWithZero/Equiv.olean.server
d8a2d9f764f89a47610a45bf5f12fb4e3249b4cd94ac76a7d7781cabe2683195	57456	Mathlib/Algebra/GroupWithZero/Invertible.olean
0df7fd8254806b89469b31bdc231f03bdfb7030c97115cbf0408565b055ebf8f	30992	Mathlib/Algebra/GroupWithZero/Invertible.olean.private
a152cf4d13522db2064b69766e56fa6ece5941d7c16f872ab21942095e19cd3f	4672	Mathlib/Algebra/GroupWithZero/Invertible.olean.server
a34b215f30fc672440d1598e7afb4ae0bcc4f91d033a7ea5f745ae222afe1a4b	73344	Mathlib/Algebra/GroupWithZero/Units/Lemmas.olean
7d6169a3550c3dd8e2859362255e9da510e35765f6a4e0d3a84e0bff9554b377	80896	Mathlib/Algebra/GroupWithZero/Units/Lemmas.olean.private
75f7b8906d0ab5eaf84f9566e57f80b5984bf325c13d48e84cb25e565dcff00d	5728	Mathlib/Algebra/GroupWithZero/Units/Lemmas.olean.server
86986b244ddf3025850628f035571fbd82d040de97f8d5b09e3d28764d3ca801	533560	Mathlib/Algebra/GroupWithZero/WithZero.olean
5144f51ee06079b6b82d3a165f904cf66dc8e8e23a466dcc470f3d20203a116d	521152	Mathlib/Algebra/GroupWithZero/WithZero.olean.private
347494ad3eff5a3255148f58d39be940e21127c4fdf8f7475492dcb31dedfcf5	27464	Mathlib/Algebra/GroupWithZero/WithZero.olean.server
a72ca141bb535341ff0b8a231bb7db5d6c61423bc19970bc9d58784125ec83ff	355856	Mathlib/Algebra/Order/AddGroupWithTop.olean
4fdca022a359080d64624606048d9e4ab0194a09551f62af537c0cd1e1779a1f	198288	Mathlib/Algebra/Order/AddGroupWithTop.olean.private
783fddfce53ea80076c9fd811720a58eaa8dd2537733f5d00962bc6ed06fa239	18888	Mathlib/Algebra/Order/AddGroupWithTop.olean.server
aba5be4a2952c27e34e50f53790452427c99c84cf5241274133f00e47ecdc547	5664	Mathlib/Algebra/Order/Group/Int.olean
482bc0f5cf31f59574008fbd9ee6e54f3952a5ba1cdc4cb03120b662060748e0	3472	Mathlib/Algebra/Order/Group/Int.olean.private
ec93c5867ff339b585f2e740276d0e9927998f10556adb7edf151512b08f27a9	1320	Mathlib/Algebra/Order/Group/Int.olean.server
910a9ec80d3f7bbcd38b0e6c0ef1795e9de4e26e90f06101df3d16146b7c3e24	67488	Mathlib/Algebra/Order/Group/Lattice.olean
bbb5db3f783af7ad61f3a081b8438b60f0db57b05b7db31168dd67942c89d581	95976	Mathlib/Algebra/Order/Group/Lattice.olean.private
77af54cb36867d5b8adc13f9f255960f6eb3f1b8fa0531eac7af0a65410a39ee	7264	Mathlib/Algebra/Order/Group/Lattice.olean.server
b183e7c97ef84ef841cb7451b528bbe946090d725f89d15d73d770903e246ab0	125744	Mathlib/Algebra/Order/Group/OrderIso.olean
5b2575ad670bbe3a0243cceee352dd25572295fe8d1c5d7fe6834702138c037f	37944	Mathlib/Algebra/Order/Group/OrderIso.olean.private
850f0bea7dfd4a7a66ae8f96d650c67ea69ce78dd32d9799c763a9816d56a90a	9240	Mathlib/Algebra/Order/Group/OrderIso.olean.server
73368f498eaefd18bebce861204bab5b155facc6a65aaf8ee1a8b9b804c3bc5b	263536	Mathlib/Algebra/Order/Group/Unbundled/Abs.olean
abf80ea315d7ca625cab766eb5603ea983239ff905b7bdcf7ced15867b0a3cbc	566936	Mathlib/Algebra/Order/Group/Unbundled/Abs.olean.private
41588bd158036687cc30d3aee69909a2a6674eeb6a746b62885c5604e187078f	25768	Mathlib/Algebra/Order/Group/Unbundled/Abs.olean.server
653bb8036283b6e5f9916ae1231b24fcae2d358f6848e8337d963cd50d12e85d	43280	Mathlib/Algebra/Order/Group/Unbundled/Int.olean
6cd185e25dcbdbc1c100ebc7599595b42b3650b84e09fdf16b305c723d1e5e5c	331800	Mathlib/Algebra/Order/Group/Unbundled/Int.olean.private
2f57314d1db6c73d4d6104bcede9a5b21bff9290497742a133b9ca4fa7bcc236	8816	Mathlib/Algebra/Order/Group/Unbundled/Int.olean.server
283ae24b52dea2081a79dfdb4fedced1a1bec16b4e072ab600b4d8cf4a0204ab	9584	Mathlib/Algebra/Order/Group/Units.olean
9e48bcc65df313b28683423446517d5fc139546d6d3ff68aa7e6d7714f25bf36	16296	Mathlib/Algebra/Order/Group/Units.olean.private
0abf7ff6e77c0dce9bf90a15c24aa865076157724d2f364c8244ac9f4e55daab	1856	Mathlib/Algebra/Order/Group/Units.olean.server
1e647b3e9dad2bc85b2b5c4a3fba8054c9f1bdc852fdbeafa24eaf542d36277a	663768	Mathlib/Algebra/Order/GroupWithZero/Canonical.olean
7a263cb689b32412b109a918c2b415ebb379fa81c9f754ca9299c4f443fef7e8	759560	Mathlib/Algebra/Order/GroupWithZero/Canonical.olean.private
b0cdbe9c88a55572fc02e9c7cdb9da15632a115df9ac3acf4a8a0a00e5f87f67	33200	Mathlib/Algebra/Order/GroupWithZero/Canonical.olean.server
8f89e5f1671215db89fc240f5c3a20b8ccf44569f57e814d877919e03861e157	11032	Mathlib/Algebra/Order/Monoid/OrderDual.olean
4a311c57ab23d50ffa153d578ddf1c1609077ca131670af6019a3232bb9d4cf7	25264	Mathlib/Algebra/Order/Monoid/OrderDual.olean.private
482477d8362be9dc4e5dcedb91fd9c037138779ee20299eeaf3ab8121f48a933	1688	Mathlib/Algebra/Order/Monoid/OrderDual.olean.server
d5b935013da7327fee5eeb2091fa1a44c7f45e30c8d190cfb878bdc605160f35	16528	Mathlib/Algebra/Order/Monoid/TypeTags.olean
4c038ef17b4c923d9f75da4fa3801ea614b683c075abebc63f56eb844a8d40df	18648	Mathlib/Algebra/Order/Monoid/TypeTags.olean.private
2d35b9ee02fe92d4109f20ea3dd28806c89cf5b65993a930bef16296b3eecc0e	2352	Mathlib/Algebra/Order/Monoid/TypeTags.olean.server
60756aafdf7db1278645b192f0104334f0433136e62ab590b40f0a298032b835	169832	Mathlib/Algebra/Order/Monoid/Unbundled/TypeTags.olean
00cdde7e723ead089fc8b37f269048aea1393ca587202e928a1ea86d6d53046c	38096	Mathlib/Algebra/Order/Monoid/Unbundled/TypeTags.olean.private
519edc533bd7d54728d21561d5f556432b45f92bbf1c6069b46b83cdff5d8d88	13736	Mathlib/Algebra/Order/Monoid/Unbundled/TypeTags.olean.server
25a52be45b9ae42ed946128bde99a85fafed46fa253760aa526b70d89c0075fc	542912	Mathlib/Algebra/Order/Monoid/Unbundled/WithTop.olean
8f17e9085fec02bdeb7684a1dc22c5d1a03797f9111e5e0f8613866b88df3207	770056	Mathlib/Algebra/Order/Monoid/Unbundled/WithTop.olean.private
062b31d6e4aba77988f867217bf644cd7f79861bdcd0be823fe754df6fc3688b	55000	Mathlib/Algebra/Order/Monoid/Unbundled/WithTop.olean.server
66f90eafe89b128ddf52bd1006a31c87cbb079440c4895b73fbfb4c96591f268	121440	Mathlib/Algebra/Order/Monoid/Units.olean
37c5657c5aa29a49cfb892d05fc8e497ce2fe19ad8c5b8f1e7b1410474c30c22	53608	Mathlib/Algebra/Order/Monoid/Units.olean.private
a73fcef7cc1b1002f06edb98641640a8f8a0709b324bc92a5315bf51224a433f	6592	Mathlib/Algebra/Order/Monoid/Units.olean.server
50656d09918be2837d7ad9f55bd643f045eeea3e29e0c32b8d5d3f9aa2147500	20296	Mathlib/Algebra/Order/Monoid/WithTop.olean
75db4f9f73948347ae2a8b4bced89192fb638dad727df7b64c2460908b8348a2	52160	Mathlib/Algebra/Order/Monoid/WithTop.olean.private
6cdb56ceef057c532914085f620b2626e59c7d3532d1d9fad4db082da6958ed8	2344	Mathlib/Algebra/Order/Monoid/WithTop.olean.server
9f9065252620d5c157b8b517b71e4854f51b2cab5e6faf209f086bb37e47a271	250912	Mathlib/Algebra/Order/Nonneg/Basic.olean
690ad7829eeb6279ad364a5bcc30f768a758a8fdc50d6687c1f389738fff2757	95384	Mathlib/Algebra/Order/Nonneg/Basic.olean.private
3444d42e64f0e03329a2daa4ff111e25cabd6ad691ea648c29779392fb121236	12760	Mathlib/Algebra/Order/Nonneg/Basic.olean.server
b7989e7c342e131a46a6b7cb1cad64ae2d610e828f68a75ed2ca734899dbe3ab	131848	Mathlib/Algebra/Order/Positive/Ring.olean
05cae41d77abeee5e71c1a9c1bdaf869c6106dde8bbee543f2f02b69d3dba0cf	89072	Mathlib/Algebra/Order/Positive/Ring.olean.private
2af11d18700bb98ed925831423b1bd6f9532fedab721be7c03978ebfc8cfb2f1	7264	Mathlib/Algebra/Order/Positive/Ring.olean.server
9d6abc3ff5779ce8cefe0974b5229debe3cb3a33f0f80111f1d9724edf59d7e8	17808	Mathlib/Algebra/Order/Ring/Nat.olean
65c1d178bd666d4ae484e90a206d5b6189da444d1fd941846aea657ecb8c847b	17336	Mathlib/Algebra/Order/Ring/Nat.olean.private
5bf05933b45154e407c3e800992741d2c494f1f70d9586642a2f591ea0385afb	2160	Mathlib/Algebra/Order/Ring/Nat.olean.server
7420e6681844d948004e8221ead0e23a3f694b36c8abdb4cb7021fdb3fd46dfc	267184	Mathlib/Algebra/Order/Ring/Synonym.olean
eceedc0fd519103b251246fb2ad31cff3a6a89bf1ab6ba773b89b047085fffd5	75240	Mathlib/Algebra/Order/Ring/Synonym.olean.private
c185d6b4c8f1d2ad5473447e3473460b5d4e9458d8f16e74003eb937c804e315	13768	Mathlib/Algebra/Order/Ring/Synonym.olean.server
87f9f48cf95e813748033d53eb82459dac8e7b5ec6b8f65e727d1613e838fe16	84184	Mathlib/Algebra/Order/Ring/Unbundled/Rat.olean
4aa9870d84574277bdc86d14aecfe0c97b8263057aaf5ad72965eea833ded7db	206272	Mathlib/Algebra/Order/Ring/Unbundled/Rat.olean.private
eb3f3417eae46ececa82dda6c23bb48edc05ee35f28980cd5b2f73c96cef48ed	10464	Mathlib/Algebra/Order/Ring/Unbundled/Rat.olean.server
29f8378ab2dbd5e33a62874a7695637d34b52255f0a3f5ba3f06e35cb98e9750	82176	Mathlib/Algebra/Regular/Basic.olean
222651c4141a5880fcd580b58d4930ee4455eae91d74aae7fb8dc7fdb6b8bf26	143472	Mathlib/Algebra/Regular/Basic.olean.private
bf58df6c39aee2ae5eaaa6a7519bd9d9e8365562c3b94e0e72e75f25cf82a479	20472	Mathlib/Algebra/Regular/Basic.olean.server
9efe1b5fc5d3126fe6ca49bc5bbce78bfe9b1f820666435250bd290a76000988	67992	Mathlib/Algebra/Ring/Int/Parity.olean
0a89de89fc83b79a670e03fa16ad925fdf7042373ae0d1ea070d9d28f666853c	738664	Mathlib/Algebra/Ring/Int/Parity.olean.private
3aecd4276a719ca2fdb8870d5d48e68231ab729d9b2982fa1304aac1494726af	12504	Mathlib/Algebra/Ring/Int/Parity.olean.server
4b2873ec5c004d679dd40ce32697056a8d39e69680cd0409efca830e5c3b01e6	77312	Mathlib/Algebra/Ring/Invertible.olean
020255350c1e2405058d37f27352d6b2ab255ec6a9c48ebae4e794f46ea1bc2f	183320	Mathlib/Algebra/Ring/Invertible.olean.private
9d2d4ad7e60c17329a2227f3ff93e7e71fa18be74edb01b1b6f5990c36227730	6896	Mathlib/Algebra/Ring/Invertible.olean.server
cc0270302d61ca57c03a5f670651ea051dd2bbe79f282226ca10901013e86979	66832	Mathlib/Algebra/Ring/Rat.olean
6354ce1ebb88c948faca070e13694d3d14078eba060d843420dc0551fc51da60	60768	Mathlib/Algebra/Ring/Rat.olean.private
fa3ff1c91f515f7950c624917ddc55d6a5dc1843102dbeca535bbeaaef920882	5280	Mathlib/Algebra/Ring/Rat.olean.server
3cd6527cddac3dbff602edb4c08e160cea76a783381223049521dfa155587a8f	226336	Mathlib/Data/NNRat/Defs.olean
3fd01ca20ea9d5cf6b2b9d5cf0b11a8484acd934734ec89ee9f14b8eadca0fcb	255760	Mathlib/Data/NNRat/Defs.olean.private
13cef8d3fb98c4003fc7306cce50d70746fa7e0d45c602af43b770cbc2939e91	29496	Mathlib/Data/NNRat/Defs.olean.server
bf2e2f76a6a1dfec4213047c308225daa5d4115e8d3e381af6f638d388742ea0	11296	Mathlib/Data/Nat/Cast/NeZero.olean
7c7533425d312eccd026f28898176c49f7163d7971cac66c43e76842014ab17e	13904	Mathlib/Data/Nat/Cast/NeZero.olean.private
e8979233d2085c0920e108214c83a9b78733ca5f61f96a5131f0e2300c0f0b4e	1864	Mathlib/Data/Nat/Cast/NeZero.olean.server
cc07fd1e3c259bf01ee9f7005c13f255b332ccc24f8972ac206085260e948467	99392	Mathlib/Data/Nat/Cast/Order/Basic.olean
8b28936e07b51ad10da7b077b26590f8a9884f50e5bfa89d96a9b7d34eb082a1	76136	Mathlib/Data/Nat/Cast/Order/Basic.olean.private
2759b8f4186e3abd31683e967f5aa8f3c5cb2ef9c04b116e8c8e2462333591f7	8040	Mathlib/Data/Nat/Cast/Order/Basic.olean.server
979c0fc151956812c57448e8ba175a814679292940c879dcab9e490be2551264	157048	Mathlib/Data/PNat/Basic.olean
530f830199001837349260b653dda6072ede5d84d572cd1a78eb541892e96a19	189848	Mathlib/Data/PNat/Basic.olean.private
5631900f70163971dbb5116f13edef41646dc7934c7cd2bda050e52a983f0405	18768	Mathlib/Data/PNat/Basic.olean.server
1e96bcd33e2e754612bd7d5830adbd5b088bce1b3f97170cfbc46fe7c1540380	116184	Mathlib/Data/PNat/Defs.olean
a8d38fafeb656b38d44113b18a151042cfd0f5392e1f79268e90f30a4777a20b	107000	Mathlib/Data/PNat/Defs.olean.private
e43ba774d6e1fe6ea231f3face1e0332546f43c20623bd6c40839438fa361643	13336	Mathlib/Data/PNat/Defs.olean.server
c67545b9a9028805be8d05b463cff8d3af89d450e764649794f5e2c9c1991298	10952	Mathlib/Data/PNat/Equiv.olean
79bfb551f1037c6416c4aa008cbaf130ee5129f55d5338147af1fcbac5070c46	5312	Mathlib/Data/PNat/Equiv.olean.private
8bfdcb97ff24202472a88506993cb541e9292dd99d7cc207b754d4fbf4a6b69b	1736	Mathlib/Data/PNat/Equiv.olean.server
8cfcf50bf90ccfb92b89daffd9a167eb9bfe0cee261145fdf2e064f285591be3	34792	Mathlib/Data/PNat/Notation.olean
27713ad93f251c5d72668c5dc80c15db6896264bc1f1697bd4b9033b5012afc8	35680	Mathlib/Data/PNat/Notation.olean.private
3a464595611532e16410196f9f1d069aeccb20a8f306a45058e8ef8eb6ac7f87	2896	Mathlib/Data/PNat/Notation.olean.server
539d236c51439cb83f41cd63aef080768ec4089f2f2c8093c4893fa791783e4d	95440	Mathlib/Data/Rat/Cast/CharZero.olean
a71c1ffe3cc88a455d6e86c542765739305819f62e8d080497ced08c8325a518	108000	Mathlib/Data/Rat/Cast/CharZero.olean.private
0a58e6c8cec5bda24354127a8dd3533bbc317f05fef688426ff0e0c3e9bcfd61	7376	Mathlib/Data/Rat/Cast/CharZero.olean.server
09d4831a402e9936c4737ca662e38e047192566232a87db4bf7c5437d0475d59	122712	Mathlib/Data/Rat/Cast/Defs.olean
f473626e8f175a8a05fee4c15b2b2bfcb5051f9bba187076b8245fbf5bbbf922	282240	Mathlib/Data/Rat/Cast/Defs.olean.private
a644538a469d076fd3d66fb929a4a5dfde3b76eab9bdbde63dadfb7a7d23df8d	12536	Mathlib/Data/Rat/Cast/Defs.olean.server
cc9632c1073ef110f7ea40d365b454da4d06b3d63f012255c358954f11c61c65	122680	Mathlib/Data/Rat/Defs.olean
1527c6c34eb28c3bbf05059b4a8c1b24bcb1ef08719fae079f6f92961dc6e2b3	127904	Mathlib/Data/Rat/Defs.olean.private
eb701fe45e83a5a1ef7db608d571c2ae0045dbdfdb629354444377851a8ad981	16776	Mathlib/Data/Rat/Defs.olean.server
ad3bdb8d789d8a6753980696949eb1973643120d6efd34a05eec8587ffc9001f	70584	Mathlib/Data/Rat/Init.olean
51bc46521460849f129124b4f22bb62694f6d72715c3dad676489277d6dfc0c2	56448	Mathlib/Data/Rat/Init.olean.private
f2736bd95d6e574dcbeeb8e2a1bc3d9863ed978d8b05c741f26fe9ee24b58019	7248	Mathlib/Data/Rat/Init.olean.server
82efb0a31713cec6f12f29d755386d05901126319704a54bbd80333726e2e2bd	75816	Mathlib/Data/Rat/Lemmas.olean
b73db5c7ab3ae0e97dada4777497550975e590ebc04a6973485f8240ac217beb	298136	Mathlib/Data/Rat/Lemmas.olean.private
09ea6208f9b105b54c114d3eecbd2946daacec308d4690ade2517c7778d9f01e	16496	Mathlib/Data/Rat/Lemmas.olean.server
3b43a8f3cb8c60fac3bc041eccd451e113bfd99cee3b00491d8e8ad0d6850d15	9376	Mathlib/Lean/Expr/Rat.olean
fef9e3c37692b33911b0726df1d598f27cb65c2104c4321b8a101207230cb669	53760	Mathlib/Lean/Expr/Rat.olean.private
7d56e41e769b3f7c233dd39d951d411686687fe6668059901de9b8154adb5a6c	2928	Mathlib/Lean/Expr/Rat.olean.server
cd2e08dd35f42cb8cbc27c04e000d58b70d45b67a82b66d5312759e326962f1e	56616	Mathlib/Tactic/HaveI.olean
37e57fdcc3f022c40b47271868a5f31eff437d3c5f8cf13a3c8ef49dad2f11a6	96664	Mathlib/Tactic/HaveI.olean.private
aa73c0e9b54d8aef8e8cc5ae7c53196ad8696f9e5f630bb0e8608a21df1fcc76	3680	Mathlib/Tactic/HaveI.olean.server
809e5f736d202b33ff8bc524d4ee6bd18078d0ca79cdcc947308259a1b4e2f83	800680	Mathlib/Tactic/NormNum/Basic.olean
be0e7dbbe552e98b53c8f40d13ed750e008538844d057c7a90b5dc9b6dd48a40	2712040	Mathlib/Tactic/NormNum/Basic.olean.private
77a4b3f929afecab3cc9e7e357e1a373a7d75cdef19ed6e85aee7e157b7eb7ff	30128	Mathlib/Tactic/NormNum/Basic.olean.server
c29d8d46db90be4d399e898e8c14174cba4988c36d95d8f5871bc61041bbfab2	681496	Mathlib/Tactic/NormNum/Core.olean
5a566d47c7afdaa0fed78f6ab2ca45575b974bef4eaae5dfdbb4645629a52fa3	1435192	Mathlib/Tactic/NormNum/Core.olean.private
ac235ccc3aff63497b3387507dac2f26b9873784a2caf47e6574d0106b55c82a	23616	Mathlib/Tactic/NormNum/Core.olean.server
3623745ebfbd32af628411a8afec9f2828b8f3ecb8ce2944cef85ca8c0f03375	333232	Mathlib/Tactic/NormNum/Inv.olean
83950458ae9906d47e487f77a6b3e49a9eabb4cd48daec3abdc4c33b36632f31	1067224	Mathlib/Tactic/NormNum/Inv.olean.private
38154455d58215c36becec6d5e1d292855c39f3fad99d9888dd325a80e644679	9744	Mathlib/Tactic/NormNum/Inv.olean.server
ed63da6041a8343c0947cb34160c25d45cb22ecf1055ff9b1f2f758822db6f83	309128	Mathlib/Tactic/NormNum/Pow.olean
85fee8a143f4f4b0a9fe4247dd5d4fa4bcc50a6b83f85769a91f6fc3fae0fec9	887008	Mathlib/Tactic/NormNum/Pow.olean.private
fdbe6d7cdb08ce8bebf267a05deb148aaf77a4f7104ae593b0552573fc356706	11880	Mathlib/Tactic/NormNum/Pow.olean.server
a3e7255e39530338a11c100e858de592773e6e91b2f22f4c90f546977444e129	785256	Mathlib/Tactic/NormNum/Result.olean
94a41a0c5fe0ef3b481f66bd22ce4e46ac43727a60c3b9e1238632a19552b92b	949464	Mathlib/Tactic/NormNum/Result.olean.private
dbef29e8d195633c77db2caa828fcb7e60f219c6345b37b9da4cd013c3e7bd1e	30560	Mathlib/Tactic/NormNum/Result.olean.server
0d6d9cfc5fb5f47b125e7a85bb0126257337c279edd7a735f4c5aaf810e38061	1904	Mathlib/Tactic/Ring.olean
7e39e83ea7bd126e9f6dd9fbf87a77d58924ea51a23dff9884251c4669f3d6d8	96	Mathlib/Tactic/Ring.olean.private
21fb3bb2a5de82b01b2839105770785b3e9906077cac4b4b178ef663056e8456	96	Mathlib/Tactic/Ring.olean.server
628bc12d9f4dbe1cca113c41bdbaf0455cbfbf41d9a62020e8e788aebc8ea672	981736	Mathlib/Tactic/Ring/Basic.olean
e9a8920010f5aca6ea1fccdd50130c21ea785538089bca02c20f140a9e632df9	1677424	Mathlib/Tactic/Ring/Basic.olean.private
fbb7ff6bccffdfa87e1d7680ff5470d7275881ea7cb0f1a1399067b55e9d9ca2	27432	Mathlib/Tactic/Ring/Basic.olean.server
001fe4f564bda075942bf55e5bad2f080ca9c5a6c8d7b6176a310b7e8a4b5d49	2383448	Mathlib/Tactic/Ring/Common.olean
143a0fc609db680af7fb9307191ad48abc6a8eaa65bd21d98eefe2706745be50	3755128	Mathlib/Tactic/Ring/Common.olean.private
be283a8ca81802ef6ca8a818aa537677420b3beb5688fe200764121fc8d3cb1a	68440	Mathlib/Tactic/Ring/Common.olean.server
1096476d6330341bbfa0ac08fe7b7c1276e33932daf0b4633365041df20ca168	22168	Mathlib/Tactic/Ring/PNat.olean
67eb24638c8963f6566685cea90ed1e3b9374639198f17dd518df0d7c5773eb6	10640	Mathlib/Tactic/Ring/PNat.olean.private
921ff80b72e3ec33c7350d30f7d13fcac5c06ecad7fe268f1d09bb93a23ef9e5	2984	Mathlib/Tactic/Ring/PNat.olean.server
b350e5bf5408ff60dabf810fdccdd7ab473d1f2332746583316cba5cee522dfa	496624	Mathlib/Tactic/Ring/RingNF.olean
28dcacfb4456e140c5760debc4d430ec88bfc0106ede55bfd426871e903486dc	994880	Mathlib/Tactic/Ring/RingNF.olean.private
2e505389a808e293514e7c39ce1d1d8fa8891d39dc3b358adf73cec1acbe042e	17640	Mathlib/Tactic/Ring/RingNF.olean.server
9bb69fba43e4ae2b3b13b02358177c17bf43cb2d18c90194c87b17315bf10505	38208	Mathlib/Tactic/TryThis.olean
c7d5ae4374a37f04d80acdc663c103408780cc90182d1d2523a6c90c5f01bd43	74696	Mathlib/Tactic/TryThis.olean.private
f4db6584bfdbe2e9d4c953516c0f74d0368b592c3165533bf3f9276b88635e4c	2264	Mathlib/Tactic/TryThis.olean.server
13ac1315da1ed98ce10027e29c28a3f29b4f7c84795ca8b5c5783d28df62b078	151480	Mathlib/Util/AtomM/Recurse.olean
678dd97ee49b9fe06466e5c5af0e9d6c4e59d9b5c799d77cf33c0d5da8f4d6ca	237776	Mathlib/Util/AtomM/Recurse.olean.private
6f5de43d4d3233a9bb5cd65cca6251482967c2b8f25e062c4edfbc217e14463e	9440	Mathlib/Util/AtomM/Recurse.olean.server
92b9b48abb55a45619bab9b823288d3249c49d1894d5557e9f528481c72411db	50528	Mathlib/Util/Qq.olean
725ae7b6ad4e51eaf9d8f8c97213cd45329daffedb105ea6f2b9ca62f655353a	161160	Mathlib/Util/Qq.olean.private
f073b42d01205b81dc6761ea440b03f70fe020462c31e23df59a5af84ee77f71	5128	Mathlib/Util/Qq.olean.server
RING_FACETS_EOF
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

printf '%s  %s\n' 476a467e80aec3b576a0a173f4d0713ce3d1e3d5f46a526cac13f2ef7caf1fe9 "$GEN.lean" 670482a7ea5a296b214f10570da2bdd884e889e54a1bfd91c8839de8c9a6290a AuditSelectedPacket.lean 66d59068f64d1aa7d4973fac3e29b6c78c5657536d1c1930c14aff2c90b54222 "$M.lean" 2cf271b92db6b70a6b6e2e97e20a8e1199baf10491002c34b1945ba82615b0e5 Audit.lean 482434249dd58dc56f9dfd467ba298829237d59a26304df5fef64bb7f00169dd extra-list-proof-facets.tsv a154d32cf54dbc852850aa36337a271a06d3ab9ae431259970679510f6d366ee extra-ring-proof-facets.tsv|sha256sum -c -|tee input-check.log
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
 timeout 300 lake exe cache get Mathlib.Logic.Equiv.Fin.Rotate Mathlib.Algebra.Order.Floor.Div Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Ring
 git diff --exit-code -- lake-manifest.json lean-toolchain
)
LP=$(cd mathlib && lake env printenv LEAN_PATH);test -n "$LP"
export H3_PINNED_PACKET_LEAN_PATH="$W:$LP:$W/lean-$LVER-linux/lib/lean"
export LEAN_PATH="$H3_PINNED_PACKET_LEAN_PATH" LEAN_KERNEL_PATH="$H3_PINNED_PACKET_LEAN_PATH"
python3 - <<'CHECK_FACETS'|tee mathlib-raw-facet-check.log
from pathlib import Path
import hashlib,os
a=Path('complete-2394-proof-facets-pins.tsv').read_text().splitlines();b=Path('extra-list-proof-facets.tsv').read_text().splitlines()
c=Path('extra-ring-proof-facets.tsv').read_text().splitlines()
assert len(a)==2394 and len(b)==6 and len(c)==201 and not set(a)&set(b) and not set(a+b)&set(c)
rows=a+b+c;paths=[Path(x) for x in os.environ['H3_PINNED_PACKET_LEAN_PATH'].split(':')];total=0
assert len({x.split('\t')[2] for x in rows})==2601
for row in rows:
 sha,size,name=row.split('\t');p=next((x/name for x in paths if (x/name).is_file()),None)
 assert p is not None,(name,'MISSING PINNED MATHLIB FACET')
 assert p.stat().st_size==int(size) and hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==sha,name
 total+=int(size)
assert total==569045864
Path('complete-2601-proof-facets-pins.tsv').write_text('\n'.join(rows)+'\n')
print('fixed_standard_proof_facets_2601_of_2601; 867 raw/private/server triples; exact_bytes='+str(total))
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
early=("$GEN.lean" "$SEL.olean" AuditSelectedPacket.lean generator-strict-frontend.log selector.log selector.metrics selected-type-axioms.log selected-type-axioms.json selected-type.metrics selected-kernel.log selected-kernel.metrics selected-acceptance.log original-providers.txt ORIGINAL-PROVENANCE.json exact-actual-core-parent-and-original-donor-pins.json fetch-exact-actual-core-and-packet-donors.py actual-core-and-donors.log mathlib-raw-facet-check.log complete-2601-proof-facets-pins.tsv fixed-pins.log lean.version runtime-check.log input-check.log)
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
files=("$SEL.olean" "$M.lean" "$M.olean" Audit.lean strict.log type-axioms.log type-axioms.json kernel.log strict.metrics type.metrics kernel.metrics acceptance.log exact-actual-core-parent-and-original-donor-pins.json accepted-pure-fin-scalar-parents.json fetch-exact-actual-core-and-packet-donors.py actual-core-and-donors.log fixed-pins.log lean.version runtime-check.log standard-check.log input-check.log complete-2601-proof-facets-pins.tsv mathlib-raw-facet-check.log)
sha256sum "${files[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
A=H3-FBFC-Actual-Original-Canonical-All-Owner-Packet-Plans-Without-Extra-Width-Strict-Type-Independent-K-Dec28.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS;emit_verified_return "$A" "$A"
