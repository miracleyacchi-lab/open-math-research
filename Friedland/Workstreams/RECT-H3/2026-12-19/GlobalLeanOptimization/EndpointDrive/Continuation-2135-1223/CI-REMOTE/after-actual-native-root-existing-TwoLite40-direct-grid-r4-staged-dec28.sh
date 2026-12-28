#!/usr/bin/env bash
# Actual existing native physical Grid consumer, on already actually restored
# original native latest parent (after Eighth/caps, no old whole-proof replay).
set -euo pipefail
umask 077
: "${H3_ACTUAL_NATIVE_OBJECTS:?}" "${H3_ACTUAL_LATEST_SIX_MODULE:?}" "${H3_ACTUAL_LATEST_SIX_ROOT_RAW_PATH:?}" "${H3_ACTUAL_LATEST_SIX_ROOT_RAW_SHA:?}" "${H3_ACTUAL_CAP_LEAN_PATH:?}" "${LEAN_FIXED_BIN:?}" "${RUNNER_TEMP:?}"
parent="$H3_ACTUAL_LATEST_SIX_MODULE"
parent_raw="$(realpath "$H3_ACTUAL_LATEST_SIX_ROOT_RAW_PATH")"
objs="$(realpath "$H3_ACTUAL_NATIVE_OBJECTS")"
test "$(basename "$parent_raw")" = "$parent.olean"
printf '%s  %s\n' "$H3_ACTUAL_LATEST_SIX_ROOT_RAW_SHA" "$parent_raw" fbe75881c5aa201048e049db78da1b8a9cf6deb50366098f5ed63e18e5715109 "$objs/TwoLite40.olean" | sha256sum -c -
test "$(wc -c < "$objs/TwoLite40.olean")" = 2411008
B=$(realpath "$LEAN_FIXED_BIN");if [[ -f "$B" ]];then B=$(dirname "$B");fi
"$B/lean" --version|grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
W=$(mktemp -d "$RUNNER_TEMP/h3-actual-TwoLite-grid-consume.XXXXXXXX")
mkdir "$W/src" "$W/donors" "$W/new"
cd "$W/src"
export LEAN_PATH="$W/new:$H3_ACTUAL_CAP_LEAN_PATH"
export LEAN_KERNEL_PATH="$LEAN_PATH" H3_ACTUAL_CAP_LEAN_PATH="$LEAN_PATH" LEAN_NUM_THREADS=1
cat > "$W/src/KernelAttachActualCompleteCanonicalReadyAndOriginalCoreToExistingTwoLite40GridOnActualNativeDec28R3.lean" <<'GEN_EOF'

module
import Lean.Replay
import Lean.Util.FoldConsts
open Lean
namespace H3ExactExistingTwoLiteGridDirectDec28
def stop {α:Type}(x:String):IO α:=throw (IO.userError x)
def nm (s:String):Name:=s.toName
def c (s:String):Expr:=mkConst (nm s)
def ns:="RectangularH3.Backwards107.YearEnd."
def lookup (env:Environment)(n:Name):IO ConstantInfo:=do
  let some ci:=env.toKernelEnv.find? n | stop s!"missing exact previously accepted declaration {n}"
  pure ci
def checkDecl (env:Environment)(d:TheoremVal):IO (Environment×ConstantInfo):=do
  let next←match env.addDeclCore 0 0 (.thmDecl d) none (doCheck:=true) with
    |.ok e=>pure e
    |.error ex=>stop (←(ex.toMessageData {}).toString)
  let ci←lookup next d.name
  IO.println s!"STOCK_KERNEL_DO_CHECK_TRUE_ORIGINAL_GRID_CONSUMER {d.name}"
  pure (next,ci)

def pairTy (ty:Expr)(nmstr:String):IO (Expr×Expr):=do
  let t:=ty.headBeta
  unless t.getAppFn.isConstOf (nm nmstr)&&t.getAppNumArgs==2 do stop s!"exact {nmstr} shape mismatch {t}"
  pure (t.getAppArgs[0]!,t.getAppArgs[1]!)

def project (ty proof:Expr)(right:Bool):IO (Expr×Expr):=do
  let (a,b) ← pairTy ty "And"
  pure (if right then (b,mkApp3 (c "And.right") a b proof) else (a,mkApp3 (c "And.left") a b proof))

def appliedTy (env:Environment)(name:Name)(args:Array Expr):IO Expr:=do
  let ci←lookup env name
  unless ci.levelParams.isEmpty do stop s!"unexpected universes {name}"
  let mut t:=ci.type
  for x in args do
    let .forallE _ _ body _:=t.headBeta|stop s!"short exact original declaration {name}"
    t:=body.instantiate1 x
  pure t

def consume (env:Environment):IO (Environment×ConstantInfo):=do
  let checkName:=nm (ns++"actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28")
  let gridName:=nm (ns++"TwoLite40.grid")
  let check←lookup env checkName
  let geom←lookup env gridName
  -- The full true original physical geometry is ALREADY available in the
  -- exact old native root, not a supplied axiom and not re-elaborated here.
  IO.println s!"EXACT_EXISTING_GRID_ORIGINAL_CONST {geom.name}"
  let .forallE a ta t abi:=check.type|stop "checker first axis type"
  let .forallE b tb t bbi:=t|stop "checker second axis type"
  let .forallE n tn t nbi:=t|stop "checker width offset type"
  let (ok,ready)←pairTy t "Iff"
  let aV:=mkBVar 3;let bV:=mkBVar 2;let tV:=mkBVar 1
  let args:=#[aV,bV,tV]
  let ok4:=ok.liftLooseBVars 0 1
  let ready4:=ready.liftLooseBVars 0 1
  let rproof:=mkApp4 (c "Iff.mp") ok4 ready4 (mkAppN (mkConst checkName) args) (mkBVar 0)
  let (_,ha)←project ready4 rproof false
  let (rest,r1)←project ready4 rproof true
  let (_,hb)←project rest r1 false
  let (rest,r2)←project rest r1 true
  let (_,seats)←project rest r2 false
  let (_,core)←project rest r2 true
  let allArgs:=args++#[ha,hb,seats,core]
  let actualGridTy←appliedTy env gridName allArgs
  let value:=mkAppN (mkConst gridName) allArgs
  let conty:=mkForall a abi ta (mkForall b bbi tb (mkForall n nbi tn (mkForall (nm "ready") BinderInfo.default ok actualGridTy)))
  let conpf:=mkLambda a abi ta (mkLambda b bbi tb (mkLambda n nbi tn (mkLambda (nm "ready") BinderInfo.default ok value)))
  let name:=nm (ns++"actual_unconditional_TwoLite40_grid_at_every_original_complete_canonical_ready_dec28")
  checkDecl env {name:=name,levelParams:=[],type:=conty,value:=conpf}

def consumeStrong (env:Environment)(readyGrid:ConstantInfo):IO (Environment×ConstantInfo):=do
  let srcName:=nm (ns++"actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28")
  let src←lookup env srcName
  let .forallE a ta t abi:=src.type|stop "strong exact original first axis type"
  let .forallE b tb t bbi:=t|stop "strong exact original second axis type"
  let .forallE n tn t nbi:=t|stop "strong exact original offset type"
  let .forallE ha haTy t habi:=t|stop "strong exact original axis bound"
  let .forallE seat seatTy t sbi:=t|stop "strong exact original seats"
  let .forallE core coreTy _ cbi:=t|stop "strong exact original core"
  let aV:=mkBVar 5;let bV:=mkBVar 4;let tV:=mkBVar 3
  let proofReady:=mkAppN (mkConst srcName) #[aV,bV,tV,mkBVar 2,mkBVar 1,mkBVar 0]
  let args:=#[aV,bV,tV,proofReady]
  let gridTy←appliedTy env readyGrid.name args
  let value:=mkAppN (mkConst readyGrid.name) args
  let conTy:=mkForall a abi ta (mkForall b bbi tb (mkForall n nbi tn (mkForall ha habi haTy
    (mkForall seat sbi seatTy (mkForall core cbi coreTy gridTy)))))
  let conPf:=mkLambda a abi ta (mkLambda b bbi tb (mkLambda n nbi tn (mkLambda ha habi haTy
    (mkLambda seat sbi seatTy (mkLambda core cbi coreTy value)))))
  let name:=nm (ns++"actual_grid_from_original_true_positive_core_and_exact_real_seats_without_any_width_dec28")
  checkDecl env {name:=name,levelParams:=[],type:=conTy,value:=conPf}

def std3 (env:Environment)(roots:List Name):IO Unit:=do
  let mut todo:=roots
  let mut seen:NameSet:={}
  let mut ax:NameSet:={}
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if seen.contains n then continue
    seen:=seen.insert n
    let ci←lookup env n
    match ci with
    |.axiomInfo _=>ax:=ax.insert n
    |.inductInfo x=>todo:=x.ctors++todo
    |_=>pure ()
    todo:=ci.getUsedConstantsAsSet.toList++todo
  let names:=ax.toList
  unless names.all (fun k=>k==nm "propext"||k==nm "Classical.choice"||k==nm "Quot.sound") do stop s!"nonstandard axiom {names}"
  IO.println s!"ACTUAL_GRID_TRANSITIVE_KERNEL_AXIOMS {names}; visited={seen.toList.length}"

def sameExact (a b:ConstantInfo):Bool:=
  a.type==b.type && a.levelParams==b.levelParams && a.value? (allowOpaque:=true)==b.value? (allowOpaque:=true)
end H3ExactExistingTwoLiteGridDirectDec28
open H3ExactExistingTwoLiteGridDirectDec28

public unsafe def main (args:List String):IO Unit:=do
  let [parent,donorFile,out,outFile]:=args|stop "actual native/final cap parent, exact already verified donor paths list, output module, output path"
  initSearchPath (←findSysroot)
  let some lp←IO.getEnv "H3_ACTUAL_CAP_LEAN_PATH"|stop "missing actual native parent path"
  searchPathRef.set ((lp.splitOn ":").map System.FilePath.mk)
  let imports:Array Import:=#[{module:=nm parent}]
  IO.eprintln "TWO_LITE_DIRECT_NO_FRONTEND_ACTUAL_NATIVE_KERNEL_IMPORT_START"
  let orig←importModules imports {} 0 (loadExts:=false)
  IO.eprintln "TWO_LITE_DIRECT_NO_FRONTEND_ACTUAL_NATIVE_KERNEL_IMPORT_DONE"
  let originalGrid:=nm (ns++"TwoLite40.grid")
  let grid←lookup orig originalGrid
  IO.println s!"EXISTING_ACTUAL_NATIVE_GRID_PRESENT_WITHOUT_REPROOF {grid.name}"
  -- Raw original canonical arithmetic, flow and packet checked returns only.
  -- The physical GridSpan theorem must already be in the actual old native
  -- environment; this deliberately cannot fall back to importing external roots.
  let mut raw:Std.HashMap Name (Array ConstantInfo):={}
  let mut keep:Array CompactedRegion:=#[]
  for f in ((←IO.FS.readFile donorFile).splitOn "\n").filter (!·.isEmpty) do
    let (md,region)←readModuleData ⟨f⟩
    keep:=keep.push region
    for ci in md.constants do
      let prior:=(raw[ci.name]?).getD #[]
      raw:=raw.insert ci.name (prior.push ci)
  let roots:List Name:=[nm (ns++"actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28"),
    nm (ns++"actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28")]
  let mut todo:=roots
  let mut seen:NameSet:={}
  let mut add:Std.HashMap Name ConstantInfo:={}
  let mut plan:Array String:=#[]
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if seen.contains n then continue
    seen:=seen.insert n
    if let some existing:=orig.toKernelEnv.find? n then
      for v in (raw[n]?).getD #[] do
        unless existing.type==v.type && existing.levelParams==v.levelParams do stop s!"original native shared canonical definition type changed {n}"
        match existing,v with
        |.defnInfo x,.defnInfo y=>unless x.value==y.value do stop s!"original native canonical definition body changed {n}"
        |.opaqueInfo x,.opaqueInfo y=>unless x.value==y.value do stop s!"original native canonical opaque body changed {n}"
        |_,_=>pure ()
      continue
    let candidates:=(raw[n]?).getD #[]
    if candidates.isEmpty then stop s!"missing canonical exact selected proof dependency {n}"
    let ci:=candidates[0]!
    for x in candidates do
      unless sameExact ci x do stop s!"different exact canonical donor proof bodies {n}"
    if ci.isUnsafe || ci.isPartial || ci.getUsedConstantsAsSet.contains (nm "sorryAx") then stop s!"unsafe/sorry canonical original {n}"
    match ci with
    |.axiomInfo _|.quotInfo _=>stop s!"new axiom forbidden {n}"
    |.inductInfo i=>todo:=i.all++i.ctors++todo
    |.ctorInfo x=>todo:=x.induct::todo
    |.recInfo x=>todo:=x.all++todo
    |_=>pure ()
    add:=add.insert n ci
    plan:=plan.push n.toString
    todo:=ci.getUsedConstantsAsSet.toList++todo
  IO.FS.writeFile (outFile++".selected-original-names.txt") (String.intercalate "\n" plan.toList++"\n")
  let fresh←Lean.Environment.replay add (orig.setMainModule (nm out))
  let mut cs:Array ConstantInfo:=#[]
  for (n,ci) in add.toList do
    let got←lookup fresh n
    unless sameExact ci got do stop s!"selected canonical original changed after kernel replay {n}"
    cs:=cs.push got
  IO.println s!"ALREADY_ACCEPTED_CANONICAL_FLOW_SELECTED_EXACT_STOCK_DO_CHECK_TRUE {cs.size}; raw donor regions retained {keep.size}"
  let (withReady,actual)←consume fresh
  let (endEnv,strong)←consumeStrong withReady actual
  let g←lookup endEnv originalGrid
  unless sameExact grid g do stop "exact original physical Grid changed"
  cs:=(cs.push actual).push strong
  std3 endEnv [actual.name,strong.name]
  let md:ModuleData:={isModule:=false,imports:=imports,constNames:=cs.map (·.name),constants:=cs,extraConstNames:=#[],entries:=#[]}
  saveModuleData ⟨outFile⟩ (nm out) md
  IO.println s!"ACTUAL_COMPLETE_CANONICAL_READY_TO_EXISTING_ORIGINAL_PHYSICAL_GRID {actual.name}; declarations={cs.size}; no_cut_without_actual_current_root_consumption"
GEN_EOF
cat > "$W/src/AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28.lean" <<'AUD_EOF'
module
import Lean
open Lean
namespace H3OriginalTwoLiteGridIndependentRawAuditDec28
def stop {α:Type}(s:String):IO α:=throw (IO.userError s)
def nm (s:String):Name:=s.toName
def ns:="RectangularH3.Backwards107.YearEnd."
def lookup (m:ModuleData)(n:String):IO ConstantInfo:=do
  let some ci:=m.constants.find? (fun x=>x.name==nm (ns++n))|stop s!"missing actual raw constant {n}"
  pure ci
def dropProofBinders (t:Expr)(count:Nat):IO Expr:=do
  let mut t:=t
  for _ in [:count] do
    let .forallE _ _ b _:=t|stop "short original Grid signature"
    if b.hasLooseBVar 0 then stop "original Grid result depends on an actual guard in a non-propositional way"
    t:=b.lowerLooseBVars 1 1
  pure t
end H3OriginalTwoLiteGridIndependentRawAuditDec28
open H3OriginalTwoLiteGridIndependentRawAuditDec28
public unsafe def main (args:List String):IO Unit:=do
  let [native,canonical,received]:=args|stop "actual original geometry raw, accepted canonical raw, new grid raw required"
  let (old,ro)←readModuleData ⟨native⟩
  let (can,rc)←readModuleData ⟨canonical⟩
  let (new,rn)←readModuleData ⟨received⟩
  let keep:Array CompactedRegion:=#[ro,rc,rn]
  let grid←lookup old "TwoLite40.grid"
  let .forallE _ _ t _:=grid.type|stop "original axis1"
  let .forallE _ _ t _:=t|stop "original axis2"
  let .forallE _ _ t _:=t|stop "original offset"
  let gt←dropProofBinders t 4
  let checker←lookup can "actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28"
  let origCore←lookup can "actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28"
  let sameChecker←lookup new "actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28"
  let sameCore←lookup new "actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28"
  for (old,new) in [(checker,sameChecker),(origCore,sameCore)] do
    unless old.type==new.type&&old.value? (allowOpaque:=true)==new.value? (allowOpaque:=true) do stop "original accepted canonical proof type/body changed"
  let .forallE x xt t xi:=checker.type|stop "checker axis1"
  let .forallE y yt t yi:=t|stop "checker axis2"
  let .forallE z zt t zi:=t|stop "checker offset"
  unless t.getAppFn.isConstOf (nm "Iff")&&t.getAppNumArgs==2 do stop "actual canonical iff shape"
  let ok:=t.getAppArgs[0]!
  let expected:=mkForall x xi xt (mkForall y yi yt (mkForall z zi zt
    (mkForall (nm "ready") BinderInfo.default ok (gt.liftLooseBVars 0 1))))
  let direct←lookup new "actual_unconditional_TwoLite40_grid_at_every_original_complete_canonical_ready_dec28"
  unless direct.type==expected do stop "new actual canonical Ready to Grid exact type mismatch"
  let .forallE x xt t xi:=origCore.type|stop "core axis1"
  let .forallE y yt t yi:=t|stop "core axis2"
  let .forallE z zt t zi:=t|stop "core offset"
  let .forallE h ht t hi:=t|stop "core axis bound"
  let .forallE seat st t si:=t|stop "core exact seats"
  let .forallE core ct _ ci:=t|stop "core exact original native core"
  let expected:=mkForall x xi xt (mkForall y yi yt (mkForall z zi zt
    (mkForall h hi ht (mkForall seat si st (mkForall core ci ct (gt.liftLooseBVars 0 3))))))
  let strong←lookup new "actual_grid_from_original_true_positive_core_and_exact_real_seats_without_any_width_dec28"
  unless strong.type==expected do stop "actual original core and exact seats Grid proof type mismatch"
  IO.println s!"INDEPENDENT_ORIGINAL_TWOLITE40_TWO_EXACT_GRID_TYPES_AND_CANONICAL_ORIGINAL_BODIES_MATCH; regions={keep.size}"
AUD_EOF
cat > exact-prior-accepted-canonical-geometry-parent-pins.json <<'PINS'
[
  {
    "commit": "0c33aef1e267dcdbb2c4a8e42056fcdd0ce8dff3",
    "file": "161575874313-H3-FBFC-Exact-Native-Two-Way-Cyclic-Flow-Completeness-Pure-Min-Prefix-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "archive_bytes": 93584,
    "archive_sha": "a2551e80dfe3f7a9821dd2fe445564a1a7f0fd6878ea0e99c6e611d3487f5583",
    "members": 17,
    "raw": {
      "FBFCExactNativeCyclicFlowMinPrefixDec28R2.olean": "41b9ba275c1b83c0f6aa5eb75bcd9ff71e1ad7aacd9179e0449709a8b57a9b6e"
    }
  },
  {
    "commit": "cf85a1e5fbc17e32ff09e33c588904e26dbb741e",
    "file": "161582274360-H3-FBFC-Exact-Native-Fin-Owner-Cyclic-Flow-Completeness-Remote-Verified-Dec28R2.tar.xz.b64.txt",
    "archive_bytes": 98100,
    "archive_sha": "46183ca84f2b21f4f50a03cb8a29121b31627da0a5a1b68db7e7c538e4af42ce",
    "members": 20,
    "raw": {
      "FBFCFiniteOwnerExactCyclicFlowCompletionDec28R2.olean": "f1e99f37cd9a03628f8f3a2d8e282c22ff18b062be6531582a18779e87135326"
    }
  },
  {
    "commit": "27f3590666c960504b56471ff7e288b1d3485c2c",
    "file": "161569770345-H3-FBFC-Width-Free-Native-Existing-Core-Scalars-Remote-Verified-Dec28.tar.xz.b64.txt",
    "archive_bytes": 47980,
    "archive_sha": "4cec6653fe2f9b5ec8f2491c63db84b948507e7e09e24c1ebcec4a55a3a7f652",
    "members": 17,
    "raw": {
      "FBFCWidthCoreScalarsDec28.olean": "79d49c04ef0c4aa9444048a44019f7b0c97c991686c00afd46f4b4516ba15866"
    }
  },
  {
    "commit": "6afe3ee5dd5f3b14d7ec612ec55bad4006eb778d",
    "file": "161612224266-H3-FBFC-Actual-Original-Core-Canonical-Numerical-Complete-Physical-Pay-Room-On-Previously-Accepted-Exact-Selected-Dec28R5.tar.xz.b64.txt",
    "archive_bytes": 164024,
    "archive_sha": "20b3d6838d7c29bb740c0e5b9ced1c93339154ba6c1eb2aaa2edc5ad36c6b71e",
    "members": 26,
    "raw": {
      "FBFCActualOriginalCoreDefinitionsSelectedDec28.olean": "7c1c02e8da4748c1803555890809ee0c61cb5177163fcdbee1a84cf11053af6f",
      "FBFCNativeOriginalCoreNumericalEquivalenceDec28.olean": "fb91bd53262170c0e33799b602c89eae129bc90d5aef0dcdcdf326799c9d0cbc"
    }
  },
  {
    "commit": "cf2fb3a8035c304a28f6356bd8039fe61acd27dd",
    "file": "161622206302-H3-FBFC-Actual-Original-Canonical-All-Owner-Packet-Plans-Without-Extra-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "archive_bytes": 290144,
    "archive_sha": "35acc456514401e477c3900e0bc47375f14af28e59847bea9dfd74ad68faa6cb",
    "members": 23,
    "raw": {
      "FBFCSelectedOriginalNativePacketProofsDec28.olean": "ccaa9f39e5a81515ba6a6bc44c6bc28475c03c5c937f537ff8e376a190d377e5",
      "U5GeneralPositiveOriginalPacketPlansOnExactExistingCoreOnlyDec28.olean": "7eef653811262484f847ae5d26cd225f97f4f1cac0ab2e90d49f4abbf7fda2be"
    }
  },
  {
    "commit": "946ef4605b5ec5adabb21b8a511abe3f82180b29",
    "file": "161637555680-H3-FBFC-Actual-Native-Original-Core-And-Accepted-Canonical-Packets-Imply-Existing-True-TwoLite40-Core-Without-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "archive_bytes": 213420,
    "archive_sha": "1158132989b0aa3ab63646cc5684a42d4a3f0c5a836ac07a14f9b25905e3e48a",
    "members": 24,
    "raw": {
      "FBFCSelectedActualExternalTwoLite40CoreOnlyDec28.olean": "5d46f2653be2dca1c76d7cd3161b94bba6b7741e6a38417e5b3070080bf03810",
      "FBFCOriginalCoreToActualExternalTwoLite40CoreDec28.olean": "8871db50b727818993175b3022229393c49ff2d225e458aece73574f9dd487ed"
    }
  },
  {
    "commit": "41fd24935c129ec39722d115294ff3809abcc7f0",
    "file": "161645540391-H3-FBFC-Actual-Existing-External-TwoLite40-Complete-Canonical-Flow-Exact-Original-Geometry-Ready-Iff-Without-Width-Strict-Type-Independent-K-Dec28.tar.xz.b64.txt",
    "archive_bytes": 163048,
    "archive_sha": "042e7a8e7eb9661967f35c7acdcc1ba3f2d759ca801421807a7952b79b965cfd",
    "members": 23,
    "raw": {
      "FBFCActualExternalTwoLite40CompleteCanonicalCoreCheckDec28.olean": "2f370bd96e6dcdb7e8571fd0aeb9f17db0e4ada938bcad7e18764a64c02e3311"
    }
  }
]
PINS
# Small strict generators first; no native imports this phase.
gen="$W/src/KernelAttachActualCompleteCanonicalReadyAndOriginalCoreToExistingTwoLite40GridOnActualNativeDec28R3.lean"
aud="$W/src/AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28.lean"
for f in "$gen" "$aud";do
    n=$(basename "$f" .lean)
    /usr/bin/time -v timeout 180 "$B/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$f" > "$W/new/$n.strict.log" 2>&1 || { tail -120 "$W/new/$n.strict.log"; exit 81; }
done
# Seven accepted prior archives, ten exact raw modules only. Complete archive
# bytes, all named member hashes and exact raw hashes are checked; no recompilation.
python3 - "$W" <<'PYTHON'|tee "$W/new/EXACT_PRIOR_DONOR_READBACK.log"
import json,hashlib,tarfile,io,urllib.request,pathlib,base64,sys
W=pathlib.Path(sys.argv[1]);H=lambda b:hashlib.sha256(b).hexdigest(); seen={}
pins=json.loads((W/'src/exact-prior-accepted-canonical-geometry-parent-pins.json').read_bytes())
for p in pins:
 url="https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/"+p['commit']+"/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/"+p['file']
 with urllib.request.urlopen(url,timeout=90) as resp: encoded=resp.read()
 buf=base64.b64decode(encoded,validate=False)
 assert len(buf)==p['archive_bytes'] and H(buf)==p['archive_sha'],p['file']
 ar=tarfile.open(fileobj=io.BytesIO(buf),mode='r:xz')
 members={x.name:ar.extractfile(x).read() for x in ar.getmembers() if x.isfile()}
 sums=members['SHA256SUMS'].decode().splitlines()
 assert len(sums)==p['members'],(p['file'],len(sums),p['members'])
 for line in sums:
  d,n=line.split('  ',1)
  assert H(members[n])==d,(p['file'],n)
 for n,sha in p['raw'].items():
  raw=members[n];assert H(raw)==sha,(p['file'],n)
  assert n not in seen,('duplicate raw',n)
  (W/'donors'/n).write_bytes(raw)
  seen[n]=sha
  print('EXACT_ACCEPTED_PRIOR_RAW',n,len(raw),sha,p['commit'])
assert len(seen)==10
(W/'src/donors.txt').write_text(''.join(str(W/'donors'/n)+'\n' for n in sorted(seen)))
PYTHON
M=ActualCanonicalAndOriginalCoreOnTheExistingNativeTwoLite40PhysicalGridDec28
awk '/^MemAvailable:/{ok=($2>=11500000)} END{exit !ok}' /proc/meminfo
if ! /usr/bin/time -v timeout 1200 "$B/lean" -j1 -M11000 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$gen" "$parent" "$W/src/donors.txt" "$M" "$W/new/$M.olean" > "$W/new/ACTUAL_KERNEL_DIRECT_GRID.log" 2>&1;then tail -120 "$W/new/ACTUAL_KERNEL_DIRECT_GRID.log";exit 82;fi
grep -F 'EXISTING_ACTUAL_NATIVE_GRID_PRESENT_WITHOUT_REPROOF' "$W/new/ACTUAL_KERNEL_DIRECT_GRID.log"
grep -F 'ACTUAL_GRID_TRANSITIVE_KERNEL_AXIOMS' "$W/new/ACTUAL_KERNEL_DIRECT_GRID.log"
test "$(grep -c '^STOCK_KERNEL_DO_CHECK_TRUE_ORIGINAL_GRID_CONSUMER ' "$W/new/ACTUAL_KERNEL_DIRECT_GRID.log")" = 2
if ! /usr/bin/time -v timeout 180 "$B/lean" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$aud" "$objs/TwoLite40.olean" "$W/donors/FBFCActualExternalTwoLite40CompleteCanonicalCoreCheckDec28.olean" "$W/new/$M.olean" > "$W/new/INDEPENDENT_EXACT_TWO_GRID_TYPES.log" 2>&1;then tail -120 "$W/new/INDEPENDENT_EXACT_TWO_GRID_TYPES.log";exit 83;fi
grep -F 'INDEPENDENT_ORIGINAL_TWOLITE40_TWO_EXACT_GRID_TYPES_AND_CANONICAL_ORIGINAL_BODIES_MATCH' "$W/new/INDEPENDENT_EXACT_TWO_GRID_TYPES.log"
awk '/^MemAvailable:/{ok=($2>=10000000)} END{exit !ok}' /proc/meminfo
if ! /usr/bin/time -v timeout 780 "$B/leanchecker" -v "$M" > "$W/new/INDEPENDENT_GRID_K.log" 2>&1;then tail -120 "$W/new/INDEPENDENT_GRID_K.log";exit 84;fi
grep -Fx "replaying $M" "$W/new/INDEPENDENT_GRID_K.log"
printf 'exact original native root %s %s\nexact original native physical old grid raw %s\nnew actual Grid raw %s\n' "$parent" "$H3_ACTUAL_LATEST_SIX_ROOT_RAW_SHA" fbe75881c5aa201048e049db78da1b8a9cf6deb50366098f5ed63e18e5715109 "$(sha256sum "$W/new/$M.olean"|cut -d' ' -f1)" > "$W/new/EXACT_NATIVE_PARENT_AND_ORIGINAL_GRID_AND_NEW_SHA.txt"
cp "$gen" "$aud" exact-prior-accepted-canonical-geometry-parent-pins.json "$W/new/"
printf 'actual canonical ready and original native true positive core/real seats/no added width both imply original physical Grid; actual existing native TwoLite40 original proof source raw reused; exact independent type audit2; generator ordinary strict plus actual stock kernel doCheck; standard3 only; independent K; no official finite closure/cut without true residual\n' > "$W/new/ACCEPTANCE.txt"
cd "$W/new"
find . -maxdepth 1 -type f ! -name SHA256SUMS -printf '%f\n'|LC_ALL=C sort|while IFS= read -r f;do sha256sum "$f";done > "$W/sums"
cp "$W/sums" SHA256SUMS
sha256sum -c SHA256SUMS
A="H3-Actual-Native-Original-TwoLite40-Physical-Grid-With-Canonical-Ready-And-Real-Native-Positive-Core-Without-Width-Strict-Exact-Type-Independent-K-Dec28.tar.xz"
tar -cJf "$W/$A" -T <(awk -F'  ' '{print $2}' SHA256SUMS;printf 'SHA256SUMS\n')
emit() { local a="$1" n="$2" sz sha;sz=$(wc -c < "$a");sha=$(sha256sum "$a"|cut -d' ' -f1);printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$n" "$sz" "$sha";base64 -w3000 "$a"|sed 's/^/H3_ARTIFACT_CHUNK /';printf '\nH3_ARTIFACT_END %s\n' "$sha"; }
sz=$(wc -c < "$W/$A");sha=$(sha256sum "$W/$A"|cut -d' ' -f1)
if [[ -n "${H3_ACTUAL_CAP_PUBLISH_STAGE_DIR:-}" ]];then
 stage=$(realpath "$H3_ACTUAL_CAP_PUBLISH_STAGE_DIR")
 rtemp=$(realpath "$RUNNER_TEMP")
 [[ "$stage" == "$rtemp/"* && -d "$stage" && ! -e "$stage/$A" ]]
 cp --no-clobber "$W/$A" "$stage/$A"
 test "$(sha256sum "$stage/$A"|cut -d' ' -f1)" = "$sha"
 test "$(wc -c < "$stage/$A")" = "$sz"
 (set -o noclobber;printf '%s\t%s\t%s\n' "$A" "$sz" "$sha" > "$stage/$A.actual-proof-ready.tsv")
 printf 'H3_ACTUAL_CAP_VERIFIED_ARCHIVE_STAGED %s %s %s\n' "$A" "$sz" "$sha"
elif ((sz<=600000));then emit "$W/$A" "$A";else
 split -b 450000 -d -a3 "$W/$A" "$W/$A.part"
 parts=("$W/$A".part[0-9][0-9][0-9]);test "$(cat "${parts[@]}"|sha256sum|cut -d' ' -f1)" = "$sha"
 printf 'H3_ARTIFACT_AGGREGATE_BEGIN %s %s %s %s\n' "$A" "$sz" "$sha" "${#parts[@]}"
 for p in "${parts[@]}";do emit "$p" "$(basename "$p")";done
 printf 'H3_ARTIFACT_AGGREGATE_END %s %s %s\n' "$A" "$sha" "${#parts[@]}"
fi
