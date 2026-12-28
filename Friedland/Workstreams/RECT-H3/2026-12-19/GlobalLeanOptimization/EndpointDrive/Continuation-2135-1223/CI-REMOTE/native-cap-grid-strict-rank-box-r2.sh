#!/usr/bin/env bash
# Pure exact native cap algebra; hypotheses remain explicit until genuine kernel attachment.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "${CAPSULE_ID}" = 'native-cap-grid-strict-rank-box-r2'
[[ "${CAPSULE_COMMIT}" =~ ^[0-9a-f]{40}$ ]]
[[ "${CAPSULE_SHA}" =~ ^[0-9a-f]{64}$ ]]
W=$(mktemp -d "$RUNNER_TEMP/h3-fbfc-core-replay.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
M=H3ActualTwoLiteNativeRankBoxAlgebraDec28
LVER=4.33.1
ML=0df444a360eaa60ab8c11dca51a86af692955474
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
cd "$W"
printf 'capsule=%s commit=%s path=%s sha=%s mathlib_pin=%s mathlib_imported=no_official_runtime_only lean=%s runtime_sha=%s\n' "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$ML" "$LVER" "$LDIG" | tee fixed-pins.log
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


cat > KernelAttachActualPureCapsToSelectedVerifiedEighthDec28R3.lean <<'SRC_0'
module
import Lean.Replay
import Lean.Util.FoldConsts
open Lean

namespace H3ActualNativeABCapDirectDec28
def stop {α:Type} (s:String):IO α:=throw (IO.userError s)
def nm (s:String):Name:=s.toName
def c (s:String):Expr:=mkConst (nm s)
def ns:="RectangularH3.Backwards107.YearEnd."
def pureNS:="H3ExactNativeCapProofAlgebraDec28."
def outputNS:=ns++"NativeSixAfterExactOriginalA949B5618AndTheVerifiedEighthOnTheSameRootDec28."
def nativeEighthNS:=ns++"NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28."
def p (s:String):Expr:=c (pureNS++s)
def out (s:String):Expr:=c (outputNS++s)
def old (s:String):Expr:=c (ns++s)
def andE (a b:Expr):Expr:=mkApp2 (c "And") a b
def iffE (a b:Expr):Expr:=mkApp2 (c "Iff") a b
def refl (a:Expr):Expr:=mkApp (c "Iff.rfl") a

def lookup (e:Environment)(n:Name):IO ConstantInfo:=do
  let some ci:=e.toKernelEnv.find? n | stop s!"missing exact kernel declaration {n}"
  pure ci

def addChecked (e:Environment)(d:Declaration):IO (Environment×ConstantInfo):=do
  let next←match e.addDeclCore 0 0 d none (doCheck:=true) with
    |.ok x=>pure x
    |.error ex=>stop (←(ex.toMessageData {}).toString)
  let n←match d with
    |.defnDecl x=>pure x.name
    |.thmDecl x=>pure x.name
    |_=>stop "unexpected generated declaration kind"
  let ci←lookup next n
  IO.println s!"ACTUAL_NEW_STOCK_KERNEL_DO_CHECK_TRUE {n}"
  pure (next,ci)

def defD (s:String)(t v:Expr):Declaration:=
  .defnDecl {name:=nm (outputNS++s),levelParams:=[],type:=t,value:=v,hints:=.abbrev,safety:=.safe}
def thmD (s:String)(t v:Expr):Declaration:=
  .thmDecl {name:=nm (outputNS++s),levelParams:=[],type:=t,value:=v}

def applyType (e:Environment)(f:Name)(args:Array Expr):IO Expr:=do
  let ci←lookup e f
  unless ci.levelParams.isEmpty do stop s!"unexpected universe parameters for {f}"
  let mut t:=ci.type
  for x in args do
    let .forallE _ _ body _:=t | stop s!"too many exact application args {f}"
    t:=body.instantiate1 x
  pure t

def specialize (env:Environment)(n:Name)(args:List (String×Expr))(count:Nat):IO Expr:=do
  let ci←lookup env n
  unless ci.levelParams.isEmpty do stop s!"unexpected levels {n}"
  let mut t:=ci.type
  let mut app:=mkConst n
  for _ in [:count] do
    let .forallE bn _ body _:=t | stop s!"short actual constant signature {n}"
    let some found:=args.find? (fun q=>q.1==bn.toString) | stop s!"unexpected actual implicit binder {n} {bn}"
    app:=mkApp app found.2
    t:=body.instantiate1 found.2
  pure app

def congr (env:Environment)(a b d f pa pb:Expr):IO Expr:=do
  let funE←specialize env (nm "and_congr") [("a",a),("b",b),("c",d),("d",f)] 4
  pure (mkApp2 funE pa pb)

def trans (env:Environment)(a b d pa pb:Expr):IO Expr:=do
  let funE←specialize env (nm "Iff.trans") [("a",a),("b",b),("c",d)] 3
  pure (mkApp2 funE pa pb)

def delta (env:Environment)(e:Expr):IO Expr:=do
  let t:=e.headBeta
  let .const n ls:=t.getAppFn | stop s!"not a delta constant for exact scope exposure {t}"
  unless ls.isEmpty do stop s!"unexpected universe parameters for scope delta {n}"
  let ci←lookup env n
  let .defnInfo d:=ci | stop s!"scope exposure is not a definition {n}"
  pure ((mkAppN d.value t.getAppArgs).headBeta)

def exposeAnd (env:Environment)(e:Expr):IO (Expr×Expr):=do
  let mut t:=e.headBeta
  for _ in [:48] do
    if t.getAppFn.isConstOf (nm "And") && t.getAppNumArgs==2 then
      return (t.getAppArgs[0]!,t.getAppArgs[1]!)
    t←delta env t
  stop "did not expose exact And predicate within fixed delta depth"

def aProj (env:Environment)(ty proof:Expr)(right:Bool):IO (Expr×Expr):=do
  let (a,b)←exposeAnd env ty
  pure (if right then (b,mkApp3 (c "And.right") a b proof) else (a,mkApp3 (c "And.left") a b proof))

def aIntro (env:Environment)(ty pa pb:Expr):IO Expr:=do
  let (a,b)←exposeAnd env ty
  pure (mkApp4 (c "And.intro") a b pa pb)

def lambda3 (body:Expr):Expr :=
  mkLambda (nm "a") BinderInfo.default (c "Nat")
    (mkLambda (nm "b") BinderInfo.default (c "Nat")
      (mkLambda (nm "r") BinderInfo.default (c "Nat") body))

def at3 (f:Expr)(shift:Nat:=0):Expr:=mkApp3 f (mkBVar (shift+2)) (mkBVar (shift+1)) (mkBVar shift)

def needOfBox (env:Environment)(box:Expr):IO Expr:=do
  let t←delta env (mkApp box (p "WholeA"))
  let .forallE an aty t abi:=t | stop "no actual first box binder"
  let .forallE bn bt t bbi:=t | stop "no actual second box binder"
  let .forallE rn rt t rbi:=t | stop "no actual rank box binder"
  let .forallE _ _ rest _:=t | stop "no actual B-scope binder"
  if rest.hasLooseBVar 0 then stop "actual box Need depends on proof of membership; no abstraction"
  pure (mkLambda an abi aty (mkLambda bn bbi bt (mkLambda rn rbi rt (rest.lowerLooseBVars 1 1))))

def exactPredicates (env:Environment)(fa fb:Expr):IO (Array Expr):=do
  -- All actual named scope transformations below are fixed original bodies.
  -- Extract their true predicates, not summaries or guessed symbols.
  let origA:=old "NativeFiniteAAfterf41a4041Dec27"
  let early:=mkApp (old "ActualFiniteTwoChecksAndOriginalSixUnpaidDec27") origA
  let (lower,chart)←exposeAnd env (at3 early)
  let (_,six)←exposeAnd env lower
  let quota:=mkApp (old "TrueNarrowThreeFinitePortsAndEveryPositiveOriginalBankDec27") origA
  let (_,qrest)←exposeAnd env (at3 quota)
  let (q,_)←exposeAnd env qrest
  let dual:=mkApp (old "LiteralDualFiniteReductionDec27") origA
  let (_,d)←exposeAnd env (at3 dual)
  let (_,parity)←exposeAnd env (at3 fb)
  -- "fa" is the actual same root scope; later stock kernel validates it
  -- against the pure explicit cap/prune combinators applied to these bodies.
  unless !fa.hasLooseBVars && !fb.hasLooseBVars do stop "nonclosed old actual finite predicates"
  pure #[lambda3 six,lambda3 chart,lambda3 q,lambda3 d,lambda3 parity]

partial def ignoreGuardProofs (ty proof:Expr):Expr:=
  match ty.headBeta with
  |.forallE bn bt body bi=>mkLambda bn bi bt (ignoreGuardProofs body proof)
  |_=>proof

def exactPoint (env:Environment)(need:Expr)(a b r:Nat)(names:List String):IO (Expr×Expr):=do
  let some name:=names.find? (fun n=>(env.toKernelEnv.find? (nm n)).isSome) | stop "missing an accepted original FA point Grid proof"
  IO.println s!"REUSE_EXACT_OLD_GRID {name}"
  let ty:=mkApp3 need (mkNatLit a) (mkNatLit b) (mkNatLit r)
  let nd←delta env ty
  pure (ty,ignoreGuardProofs nd (c name))

def makeSub (env:Environment)(ty:Expr)(depth:Nat):IO Expr:=do
  -- Extract the exact forall domains demanded by the accepted pure lemma.
  let .forallE an aty t abi:=ty | stop "bad external Scope inclusion axis 1"
  let .forallE bn bt t bbi:=t | stop "bad external Scope inclusion axis 2"
  let .forallE rn rt t rbi:=t | stop "bad external Scope inclusion rank"
  let .forallE pn pt result pbi:=t | stop "bad external Scope inclusion proof"
  let (capType,capPf)←aProj env (pt.liftLooseBVars 0 1) (mkBVar 0) true
  let mut srcTy:=pt.liftLooseBVars 0 1
  let mut srcPf:=mkBVar 0
  for _ in [:depth] do
    let (t,v)←aProj env srcTy srcPf false
    srcTy:=t;srcPf:=v
  let (wantBase,wantCap)←exposeAnd env result
  -- Terms are type-checked against these precise original old target domains
  -- by stock addDeclCore, not assumed from printed projection lengths.
  let body:=mkApp4 (c "And.intro") wantBase wantCap srcPf capPf
  IO.println s!"ORIGINAL_SCOPE_PROJECTION_DEPTH {depth}; source_type_head {srcTy.getAppFn}; cap_type_head {capType.getAppFn}"
  pure (mkLambda an abi aty (mkLambda bn bbi bt (mkLambda rn rbi rt (mkLambda pn pbi pt body))))

def install (start:Environment):IO (Environment×Array ConstantInfo):=do
  let oldRoot←lookup start (nm (nativeEighthNS++"exactCurrent"))
  let oldAfter←lookup start (nm (nativeEighthNS++"after"))
  let some rhs:=oldAfter.value? | stop "missing actual Eighth after body"
  unless oldRoot.type.getAppFn.isConstOf (nm "Iff") && oldRoot.type.getAppNumArgs==2 &&
    oldRoot.type.getAppArgs[1]! == c (nativeEighthNS++"after") do stop "unexpected actual Eighth root shape"
  let h:=oldRoot.type.getAppArgs[0]!
  let (preSlot,other)←exposeAnd start rhs
  let (fa,rest)←exposeAnd start other
  let (fb,fc)←exposeAnd start rest
  let box:=old "BoxExceptActual199"
  unless fa.getAppFn==box && fb.getAppFn==box && fc.getAppFn==box do stop "actual exact three native finite box terms not found"
  let faargs:=fa.getAppArgs
  let fbargs:=fb.getAppArgs
  let fcargs:=fc.getAppArgs
  unless faargs.size==2 && fbargs.size==2 && fcargs.size==2 && faargs[0]! == fbargs[0]! && faargs[0]! == fcargs[0]! do stop "actual finite boxes differ in roster"
  let G:=faargs[0]!
  let A:=faargs[1]!
  let B:=fbargs[1]!
  let O←needOfBox start (old "Box193")
  let N←needOfBox start (mkApp box G)
  let pred←exactPredicates start A B
  let mut env:=start
  let mut cs:Array ConstantInfo:=#[]
  for (s,v) in [("originalNeed",O),("actualNeed",N),("sixNonhit",pred[0]!),("chartNonhit",pred[1]!),("quotaNonhit",pred[2]!),("dualNonhit",pred[3]!),("parityNonhit",pred[4]!)] do
    let (e,ci)←addChecked env (defD s (p "Pred") v)
    env:=e;cs:=cs.push ci
  let O:=out "originalNeed";let N:=out "actualNeed"
  let six:=out "sixNonhit";let chart:=out "chartNonhit"
  let quota:=out "quotaNonhit";let dual:=out "dualNonhit";let parity:=out "parityNonhit"
  let compat:=mkApp2 (old "finite_box_exact_except_valid_199") G (old "actual_literal679_FA47_true_nine_upper_and_four_short_five_all_six_valid_dec26")
  let early:=mkApp (old "every_genuine_box_exactly_the_same_box_without_two_real_charts_and_the_physical_six_dec27") G
  let qu:=mkApp (old "arbitrary_original_finite_port_after_every_genuine_quota_adds_two_real_rank_ceilings_dec27") G
  let du:=mkApp (old "all_original_finite_boxes_at_every_roster_after_two_consecutive_physical_owner_counts_dec27") G
  let par:=mkApp (old "every_real_finite_input_needs_only_misses_of_the_one_floor_parity_clipped_middle_two_dec27") G
  -- Pure proof type's exact binder applications are used to extract native
  -- supplier obligations; all hypotheses supplied by already accepted terms.
  let extName:=nm (pureNS++"actual_external_original_cap_supplier")
  for (s,W,E,R,origEq,depth) in [
      ("oldAactualCapSupplier",p "WholeA",c "RectangularH3.QuickChecked55.A",949,c "RectangularH3.QuickChecked55.exactA",12),
      ("oldBactualCapSupplier",p "WholeB",c "RectangularH3.Checked52.B",5618,c "RectangularH3.Checked52.exactB",10)
    ] do
    let args:=#[O,W,E,mkNatLit R,origEq]
    let nextTy←applyType env extName args
    let .forallE _ subTy body _:=nextTy | stop "pure external exact proof missing sub"
    let subPf←makeSub env subTy depth
    let (e,sc)←addChecked env (thmD (s++"_exactOriginalScopeInclusion") subTy subPf)
    env:=e;cs:=cs.push sc
    let sub:=out (s++"_exactOriginalScopeInclusion")
    let typ:=body.instantiate1 sub
    let (e,ci)←addChecked env (thmD s typ (mkAppN (mkConst extName) (args.push sub)))
    env:=e;cs:=cs.push ci
  for (s,a,b,r,names) in [
      ("p94",13,13,94,["FAReal1317.grid_span_13_13_30_94","RectangularH3.FAReal1317.grid_span_13_13_30_94"]),
      ("p267",22,23,267,["H3FALinear.solved267"]),
      ("p122",15,15,122,["H3FALinear.solved122"]),
      ("p212",19,21,212,["RectangularH3.Reduced40.gridFA49_19_21_43_212"]),
      ("p143",14,19,143,["RectangularH3.Reduced40.gridFA49_14_19_36_143"])
    ] do
    let (t,v)←exactPoint env N a b r names
    let (e,ci)←addChecked env (thmD s t v)
    env:=e;cs:=cs.push ci
  let Acapped:=mkApp2 box G (mkApp2 (p "Cap") A (mkNatLit 949))
  let Bcapped:=mkApp2 box G (mkApp2 (p "Cap") B (mkNatLit 5618))
  let pureA:=mkAppN (p "exact_native_A949_cap") #[O,N,six,chart,quota,dual,compat,early,qu,du,
    out "oldAactualCapSupplier",out "p94",out "p267",out "p122",out "p212",out "p143"]
  let pureB:=mkAppN (p "exact_native_B5618_cap") #[O,N,six,chart,quota,dual,parity,compat,early,qu,du,par,out "oldBactualCapSupplier"]
  let (e,ca)←addChecked env (thmD "realUnchangedNativeFA949" (iffE fa Acapped) pureA)
  env:=e;cs:=cs.push ca
  let (e,cb)←addChecked env (thmD "realUnchangedNativeFB5618" (iffE fb Bcapped) pureB)
  env:=e;cs:=cs.push cb
  let newAfter:=andE preSlot (andE Acapped (andE Bcapped fc))
  let (e,z)←addChecked env (defD "after" (mkSort Level.zero) newAfter)
  env:=e;cs:=cs.push z
  let biff←congr env fb fc Bcapped fc (out "realUnchangedNativeFB5618") (refl fc)
  let aiff←congr env fa rest Acapped (andE Bcapped fc) (out "realUnchangedNativeFA949") biff
  let full←congr env preSlot other preSlot (andE Acapped (andE Bcapped fc)) (refl preSlot) aiff
  let oldProp:=c (nativeEighthNS++"after")
  let (e,ci)←addChecked env (thmD "only_the_original_A949_and_B5618_caps_change_and_all_other_exact_slots_remain" (iffE oldProp (out "after")) full)
  env:=e;cs:=cs.push ci
  let pp←trans env h oldProp (out "after") (c (nativeEighthNS++"exactCurrent")) (out "only_the_original_A949_and_B5618_caps_change_and_all_other_exact_slots_remain")
  let (e,ci)←addChecked env (thmD "exactCurrent" (iffE h (out "after")) pp)
  env:=e;cs:=cs.push ci
  let again←lookup env oldRoot.name
  unless again.type==oldRoot.type && again.value? (allowOpaque:=true)==oldRoot.value? (allowOpaque:=true) do stop "old Eighth original type/body changed"
  IO.println "ACTUAL_NATIVE_EIGHTH_ROOT_AND_U1_U2_U4_FC_TERMS_UNCHANGED_ONLY_REAL_949_5618_CAPS"
  pure (env,cs)

def axiomScan (env:Environment)(roots:List Name):IO Unit:=do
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
  let out:=ax.toList
  unless out.all (fun n=>n==nm "propext" || n==nm "Classical.choice" || n==nm "Quot.sound") do stop s!"new nonstandard transitive axiom {out}"
  IO.println s!"EXACT_ACTUAL_TRANSITIVE_KERNEL_AXIOMS {out}; visited={seen.toList.length}"
end H3ActualNativeABCapDirectDec28

open H3ActualNativeABCapDirectDec28
public unsafe def main(args:List String):IO Unit:=do
  let [parent,pureFile,outName,outFile]:=args | stop "actual selected original cap module, exact pure proof raw, output module and path required"
  initSearchPath (←findSysroot)
  let some lp←IO.getEnv "H3_ACTUAL_CAP_LEAN_PATH" | stop "missing actual exact native proof path"
  searchPathRef.set ((lp.splitOn ":").map System.FilePath.mk)
  let imports:Array Import:=#[{module:=nm parent}]
  IO.eprintln "CAP_DIRECT_ACTUAL_EIGHTH_AND_SELECTED_EXTERNAL_TERMS_KERNEL_IMPORT_START"
  let orig←importModules imports {} 0 (loadExts:=false)
  IO.eprintln "CAP_DIRECT_ACTUAL_EIGHTH_AND_SELECTED_EXTERNAL_TERMS_KERNEL_IMPORT_DONE"
  let (md,reg)←readModuleData ⟨pureFile⟩
  let keep:Array CompactedRegion:=#[reg]
  let raw:Std.HashMap Name ConstantInfo:=md.constants.foldl (fun m ci=>m.insert ci.name ci) {}
  let mut todo:List Name:=[nm (pureNS++"exact_native_A949_cap"),nm (pureNS++"exact_native_B5618_cap"),nm (pureNS++"actual_external_original_cap_supplier")]
  let mut seen:NameSet:={}
  let mut add:Std.HashMap Name ConstantInfo:={}
  let mut plan:Array String:=#[]
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if seen.contains n then continue
    seen:=seen.insert n
    if (orig.toKernelEnv.find? n).isSome then continue
    let some ci:=raw[n]? | stop s!"exact pure accepted object dependency not in native kernel {n}"
    if ci.isUnsafe || ci.isPartial || ci.getUsedConstantsAsSet.contains (nm "sorryAx") then stop s!"non-safe actual pure declaration {n}"
    match ci with
    |.axiomInfo _|.quotInfo _=>stop s!"cannot introduce new axiom {n}"
    |.inductInfo i=>todo:=i.all++i.ctors++todo
    |.ctorInfo x=>todo:=x.induct::todo
    |.recInfo x=>todo:=x.all++todo
    |_=>pure ()
    add:=add.insert n ci
    plan:=plan.push n.toString
    todo:=ci.getUsedConstantsAsSet.toList++todo
  IO.FS.writeFile (outFile++".selected-pure-names.txt") (String.intercalate "\n" plan.toList++"\n")
  let fresh←Lean.Environment.replay add (orig.setMainModule (nm outName))
  let mut cs:Array ConstantInfo:=#[]
  for (n,ci) in add.toList do
    let got←lookup fresh n
    unless ci.type==got.type && ci.levelParams==got.levelParams &&
      ci.value? (allowOpaque:=true)==got.value? (allowOpaque:=true) do stop s!"pure stock replay changed original body/type {n}"
    cs:=cs.push got
  IO.println s!"EXACT_ALREADY_ACCEPTED_PURE_DEFINITIONS_AND_TERMS_SELECTED_DO_CHECK_TRUE {cs.size}; original raw data region retained"
  let (endEnv,extra)←install fresh
  cs:=cs++extra
  axiomScan endEnv [nm (outputNS++"exactCurrent"),nm (outputNS++"realUnchangedNativeFA949"),nm (outputNS++"realUnchangedNativeFB5618")]
  let md:ModuleData:={isModule:=false,imports:=imports,constNames:=cs.map (·.name),constants:=cs,extraConstNames:=#[],entries:=#[]}
  saveModuleData ⟨outFile⟩ (nm outName) md
  IO.println s!"ACTUAL_FINAL_CAP_KERNEL_DIRECT_OBJECT_DECLARATIONS {cs.size}; original pure compacted regions retained={keep.size}"
SRC_0
cat > AuditActualSelectedVerifiedEighthWithExactlyOriginalFA949FB5618RawDec28R2.lean <<'SRC_1'
module
import Lean
open Lean
namespace H3NativeExactCapsRawAuditDec28
def stop {α:Type}(x:String):IO α:=throw (IO.userError x)
def nm (s:String):Name:=s.toName
def c (s:String):Expr:=mkConst (nm s)
def ns:="RectangularH3.Backwards107.YearEnd."
def pNS:="H3ExactNativeCapProofAlgebraDec28."
def oldNS:=ns++"NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28."
def newNS:=ns++"NativeSixAfterExactOriginalA949B5618AndTheVerifiedEighthOnTheSameRootDec28."
def andE (a b:Expr):Expr:=mkApp2 (c "And") a b
def iffE (a b:Expr):Expr:=mkApp2 (c "Iff") a b
def pair (e:Expr)(n:String):IO (Expr×Expr):=do
  unless e.getAppFn.isConstOf (nm n) && e.getAppNumArgs==2 do stop s!"unexpected physical expression shape {n}"
  pure (e.getAppArgs[0]!,e.getAppArgs[1]!)
def get (md:ModuleData)(n:String):IO ConstantInfo:=do
  let some ci:=md.constants.find? (fun x=>x.name==nm n)|stop s!"missing exact raw name {n}"
  pure ci
end H3NativeExactCapsRawAuditDec28
open H3NativeExactCapsRawAuditDec28
public unsafe def main (args:List String):IO Unit:=do
  let [eighth,selected,final]:=args|stop "exact original Eighth raw, actual cap selected raw, final cap raw required"
  let (old,ro)←readModuleData ⟨eighth⟩
  let (sel,rs)←readModuleData ⟨selected⟩
  let (new,rn)←readModuleData ⟨final⟩
  let keep:Array CompactedRegion:=#[ro,rs,rn]
  unless sel.imports.size==1 &&
    sel.imports[0]!.module==nm "NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28" do
      stop "selected original cap raw does not directly import same actual Eighth"
  unless new.imports.size==1 &&
    new.imports[0]!.module==nm "NativeExactExternalFA949AndFB5618TermsOnActualPriorDec28" do
      stop "final cap raw does not directly import exact selected original cap terms"
  let oldRoot←get old (oldNS++"exactCurrent")
  let oldAfter←get old (oldNS++"after")
  let (h,actualOldAfter)←pair oldRoot.type "Iff"
  unless actualOldAfter==c (oldNS++"after") do stop "actual Eighth root after changed"
  let some before:=oldAfter.value?|stop "actual old original Eighth after value not raw definition"
  let (preSlot,rest)←pair before "And"
  let (fa,rest)←pair rest "And"
  let (fb,fc)←pair rest "And"
  let box:=c (ns++"BoxExceptActual199")
  unless fa.getAppFn==box && fb.getAppFn==box && fc.getAppFn==box do stop "actual old finite slots shape differs"
  let a:=fa.getAppArgs;let b:=fb.getAppArgs;let f:=fc.getAppArgs
  unless a.size==2 && b.size==2 && f.size==2 && a[0]! == b[0]! && a[0]! == f[0]! do stop "old actual finite roster differs"
  let ra:=mkApp2 box a[0]! (mkApp2 (c (pNS++"Cap")) a[1]! (mkNatLit 949))
  let rb:=mkApp2 box b[0]! (mkApp2 (c (pNS++"Cap")) b[1]! (mkNatLit 5618))
  let newAfter←get new (newNS++"after")
  unless newAfter.value? == some (andE preSlot (andE ra (andE rb fc))) do stop "actual caps changed some original non-cap guard, original first/second/fourth or FC"
  let capA←get new (newNS++"realUnchangedNativeFA949")
  let capB←get new (newNS++"realUnchangedNativeFB5618")
  unless capA.type==iffE fa ra && capB.type==iffE fb rb do stop "exact native A/B cap theorem types differ"
  let finalRoot←get new (newNS++"exactCurrent")
  unless finalRoot.type==iffE h (c (newNS++"after")) do stop "official exact H3 original final type differs"
  for n in ["RectangularH3.QuickChecked55.A","RectangularH3.QuickChecked55.exactA","RectangularH3.Checked52.B","RectangularH3.Checked52.exactB"] do
    let _←get sel n
    IO.println s!"ORIGINAL_EXACT_SELECTED_EXTERNAL_CAP_DECLARATION {n}"
  IO.println s!"INDEPENDENT_RAW_EXACT_FINAL_TYPE_AND_OUTSIDE_CAP_VARIABLE_BODY_AUDIT_OK; original_native_Eighth_before_unchanged; U1_U2_U4_FC bodies identical; real FA949 FB5618 only; regions={keep.size}"
SRC_1
cat > KernelAttachActualCompleteCanonicalReadyAndOriginalCoreToExistingTwoLite40GridOnActualNativeDec28R3.lean <<'SRC_2'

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
SRC_2
cat > AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28.lean <<'SRC_3'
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
SRC_3
cat > KernelAttachActualOriginalTwoLitePaidToThreeUnchangedFiniteNativeBoxGuardsDec28R2.lean <<'SRC_4'

module
import Lean.Replay
import Lean.Util.FoldConsts
open Lean
namespace H3NativePaidBoxDirectDec28
def stop {α:Type}(s:String):IO α:=throw (IO.userError s)
def nm(s:String):Name:=s.toName
def c(s:String):Expr:=mkConst (nm s)
def ns:="RectangularH3.Backwards107.YearEnd."
def ps:="H3ActualTwoLiteNativeRankBoxAlgebraDec28."
def ours:=ns++"ActualNativeFiniteBoxOutsideProvenCanonicalTwoLiteReadyDec28."
def p(s:String):Expr:=c (ps++s)
def o(s:String):Expr:=c (ours++s)
def lookup (e:Environment)(n:Name):IO ConstantInfo:=do
  let some ci:=e.toKernelEnv.find? n|stop s!"missing exact original accepted declaration {n}"
  pure ci
def firstLookup (e:Environment)(names:List String):IO Expr:=do
  let some n:=names.find? (fun n=>(e.toKernelEnv.find? (nm n)).isSome)|stop s!"actual original names missing {names}"
  IO.println s!"EXACT_ORIGINAL_DECLARATION {n}"
  pure (c n)
def addChecked (e:Environment)(d:Declaration)(name:Name):IO (Environment×ConstantInfo):=do
  let out←match e.addDeclCore 0 0 d none (doCheck:=true) with
    |.ok ee=>pure ee
    |.error ex=>stop (←(ex.toMessageData {}).toString)
  let ci←lookup out name
  IO.println s!"REAL_STOCK_KERNEL_DO_CHECK {name}"
  pure (out,ci)
def defD (name:Name)(t v:Expr):Declaration:=
 .defnDecl {name:=name,levelParams:=[],type:=t,value:=v,hints:=.abbrev,safety:=.safe}
def thmD (name:Name)(t v:Expr):Declaration:=
 .thmDecl {name:=name,levelParams:=[],type:=t,value:=v}
def delta (env:Environment)(e:Expr):IO Expr:=do
  let t:=e.headBeta
  let .const n ls:=t.getAppFn|stop "not original scope definition constant"
  unless ls.isEmpty do stop s!"scope parameter universes {n}"
  let ci←lookup env n
  let .defnInfo d:=ci|stop s!"attempt to unfold nondefinitional scope {n}"
  pure ((mkAppN d.value t.getAppArgs).headBeta)
def exposeAnd (env:Environment)(e:Expr):IO (Expr×Expr):=do
  let mut t:=e.headBeta
  for _ in [:48] do
    if t.getAppFn.isConstOf (nm "And")&&t.getAppNumArgs==2 then return (t.getAppArgs[0]!,t.getAppArgs[1]!)
    t←delta env t
  stop "unable to expose actual And"
def proj (env:Environment)(ty proof:Expr)(right:Bool):IO (Expr×Expr):=do
  let (a,b)←exposeAnd env ty
  pure (if right then (b,mkApp3 (c "And.right") a b proof) else (a,mkApp3 (c "And.left") a b proof))
def iffE (a b:Expr):Expr:=mkApp2 (c "Iff") a b
def andE (a b:Expr):Expr:=mkApp2 (c "And") a b
def applyType (e:Environment)(f:Name)(args:Array Expr):IO Expr:=do
  let ci←lookup e f
  unless ci.levelParams.isEmpty do stop "unexpected universes in exact original scope"
  let mut t:=ci.type
  for x in args do
    let .forallE _ _ body _:=t.headBeta|stop s!"short actual original constant type {f}"
    t:=body.instantiate1 x
  pure t
def specialize (env:Environment)(n:Name)(args:List (String×Expr))(count:Nat):IO Expr:=do
  let ci←lookup env n
  unless ci.levelParams.isEmpty do stop "unexpected levels"
  let mut t:=ci.type
  let mut app:=mkConst n
  for _ in [:count] do
    let .forallE bn _ body _:=t|stop s!"short implicit type {n}"
    let some found:=args.find? (fun q=>q.1==bn.toString)|stop "actual implicit parameter mismatch"
    app:=mkApp app found.2;t:=body.instantiate1 found.2
  pure app
def congr (env:Environment)(a b d f pa pb:Expr):IO Expr:=do
  let v←specialize env (nm "and_congr") [("a",a),("b",b),("c",d),("d",f)] 4
  pure (mkApp2 v pa pb)
def trans (env:Environment)(a b d pa pb:Expr):IO Expr:=do
  let v←specialize env (nm "Iff.trans") [("a",a),("b",b),("c",d)] 3
  pure (mkApp2 v pa pb)
def refl (a:Expr):Expr:=mkApp (c "Iff.rfl") a
def needOfBox (env:Environment)(boxG scope:Expr):IO Expr:=do
  let t←delta env (mkApp boxG scope)
  let .forallE an aty t abi:=t|stop "box first dimension"
  let .forallE bn bty t bbi:=t|stop "box second dimension"
  let .forallE rn rty t rbi:=t|stop "box rank"
  let .forallE _ _ body _:=t|stop "box scope membership"
  if body.hasLooseBVar 0 then stop "actual original Need depends on membership proof"
  pure (mkLambda an abi aty (mkLambda bn bbi bty (mkLambda rn rbi rty (body.lowerLooseBVars 1 1))))
def physicalPaid (env:Environment)(L rankC expected ready GGrid N Paid actualGrid:Expr):IO (Expr×Expr):=do
  -- Match actual literal Need: the old window and six subsequent original
  -- guard arguments are kept as the actual native forall domains.
  let a:=mkBVar 2;let b:=mkBVar 1;let r:=mkBVar 0
  let paidTy:=mkApp3 Paid a b r
  let needTy:=(mkApp3 N (mkBVar 3) (mkBVar 2) (mkBVar 1))
  let guards←delta env needTy
  let mut t:=guards
  let mut ds:Array (Name×Expr×BinderInfo):=#[]
  for _ in [:7] do
    let .forallE bn bt body bi:=t|stop "actual original finite Need lost one of its seven guard binders"
    ds:=ds.push (bn,bt,bi);t:=body
  if t.isForall then stop "actual box contains another guard; explicit reconstruction required"
  let winTy:=ds[0]!.2.1.liftLooseBVars 0 7
  let mut wTy:=winTy
  let mut wPf:=mkBVar 6
  let mut gs:Array Expr:=#[]
  for _ in [:5] do
    let (_,left)←proj env wTy wPf false
    let (ty,right)←proj env wTy wPf true
    gs:=gs.push left;wTy:=ty;wPf:=right
  let aV:=mkBVar 10;let bV:=mkBVar 9;let rV:=mkBVar 8;let pV:=mkBVar 7
  let rankTop←firstLookup env ["RectangularH3.Backwards107.direct_rank_top_window0711","RectangularH3.Backwards107.YearEnd.direct_rank_top_window0711"]
  let rankArgs:=#[aV,bV,rV]++gs
  let rT←applyType env rankTop.getAppFn.constName! rankArgs
  let (_,topPf)←proj env rT (mkAppN rankTop rankArgs) true
  let supplied:=mkAppN (p "actual_paid_grid_at_exact_rank") #[L,rankC,expected,ready,GGrid,actualGrid,aV,bV,rV,topPf,pV]
  let mut body:=supplied
  for (bn,bt,bi) in ds.reverse do body:=mkLambda bn bi bt body
  let prop:=mkForall (nm "a") BinderInfo.default (c "Nat") (mkForall (nm "b") BinderInfo.default (c "Nat")
    (mkForall (nm "r") BinderInfo.default (c "Nat") (mkForall (nm "paid") BinderInfo.default paidTy needTy)))
  let v:=mkLambda (nm "a") BinderInfo.default (c "Nat") (mkLambda (nm "b") BinderInfo.default (c "Nat")
    (mkLambda (nm "r") BinderInfo.default (c "Nat") (mkLambda (nm "paid") BinderInfo.default paidTy body)))
  pure (prop,v)

def install (start:Environment)(latest:String)(latestTheorem:String):IO (Environment×Array ConstantInfo):=do
  let prior←lookup start (nm latestTheorem)
  let priorType:=prior.type
  unless priorType.getAppFn.isConstOf (nm "Iff")&&priorType.getAppNumArgs==2 do stop "actual official latest root must be Iff"
  let h:=priorType.getAppArgs[0]!
  let before:=priorType.getAppArgs[1]!
  let (preSlot,rest)←exposeAnd start before
  let (fa,other)←exposeAnd start rest
  let (fb,fc)←exposeAnd start other
  let box:=c (ns++"BoxExceptActual199")
  unless fa.getAppFn==box&&fb.getAppFn==box&&fc.getAppFn==box do stop "actual latest root does not have literal three boxes; no adaptable guess"
  let a:=fa.getAppArgs;let b:=fb.getAppArgs;let f:=fc.getAppArgs
  unless a.size==2&&b.size==2&&f.size==2&&a[0]! == b[0]! && a[0]! == f[0]! do stop "actual original finite G differs"
  let G:=a[0]!
  let need←needOfBox start (mkApp box G) a[1]!
  let L←firstLookup start ["RectangularH3.L"]
  let expected←firstLookup start ["RectangularH3.expected"]
  let rankC←firstLookup start ["RectangularH3.Backwards107.smallRankHigh0225"]
  let ready←firstLookup start [ns++"actualTwoLiteCanonicalReadyDec28"]
  let GGrid←firstLookup start ["RectangularH3.GridSpan","RectangularH3.Backwards107.GridSpan"]
  let actualGrid←firstLookup start [ns++"actual_unconditional_TwoLite40_grid_at_every_original_complete_canonical_ready_dec28"]
  let paid:=mkApp3 (p "Paid") L rankC ready
  let mut env:=start
  let mut cs:Array ConstantInfo:=#[]
  for (s,v) in [("need",need),("paid",paid)] do
    let n:=nm (ours++s)
    let (e,ci)←addChecked env (defD n (p "Pred") v) n
    cs:=cs.push ci;env:=e
  let N:=o "need";let Paid:=o "paid"
  let (tp,pf)←physicalPaid env L rankC expected ready GGrid N Paid actualGrid
  let suppName:=nm (ours++"all_true_paid_rank_tops_have_their_actual_original_need")
  let (e,ci)←addChecked env (thmD suppName tp pf) suppName
  cs:=cs.push ci;env:=e
  let mut newBoxes:Array Expr:=#[]
  let mut equivalences:Array Expr:=#[]
  for (slot,prop,params) in [("FA",fa,a),("FB",fb,b),("FC",fc,f)] do
    let B:=params[1]!
    let newB:=mkApp2 (p "Remaining") Paid B
    let newProp:=mkApp2 box G newB
    let proof:=mkAppN (p "exact_box_outside_actual_paid") #[N,B,Paid,mkConst suppName]
    let n:=nm (ours++"preserving_all_original_"++slot++"_guards_outside_only_actual_proven_ready")
    let (e,ci)←addChecked env (thmD n (iffE prop newProp) proof) n
    cs:=cs.push ci;env:=e
    newBoxes:=newBoxes.push newProp;equivalences:=equivalences.push (mkConst n)
  let NA:=newBoxes[0]!;let NB:=newBoxes[1]!;let NC:=newBoxes[2]!
  let newAfter:=andE preSlot (andE NA (andE NB NC))
  let n:=nm (ours++"after")
  let (e,ci)←addChecked env (defD n (mkSort Level.zero) newAfter) n
  cs:=cs.push ci;env:=e
  let ebc←congr env fb fc NB NC equivalences[1]! equivalences[2]!
  let eabc←congr env fa other NA (andE NB NC) equivalences[0]! ebc
  let ewhole←congr env preSlot rest preSlot (andE NA (andE NB NC)) (refl preSlot) eabc
  let nn:=nm (ours++"only_actual_original_TwoLite_ready_predicate_prunes_the_three_boxes")
  let (e,ci)←addChecked env (thmD nn (iffE before (o "after")) ewhole) nn
  cs:=cs.push ci;env:=e
  let pf←trans env h before (o "after") (c latestTheorem) (mkConst nn)
  let n:=nm (ours++"exactCurrent")
  let (e,ci)←addChecked env (thmD n (iffE h (o "after")) pf) n
  cs:=cs.push ci;env:=e
  IO.println s!"ACTUAL_NATIVE_THREE_BOXES_PROVEN_READY_PRUNE_ONLY; all original G/window/Q/roster guards remain; old parent {latest}; new root candidate no cut unless exact existing true nonhit"
  pure (env,cs)
end H3NativePaidBoxDirectDec28

open H3NativePaidBoxDirectDec28
public unsafe def main (args:List String):IO Unit:=do
  let [gridParent,officialModule,officialTheorem,pureFile,outFile,outModule]:=args|
    stop "exact actual Grid parent, official module/theorem, pure paid-box raw, final path/module"
  initSearchPath (←findSysroot)
  let some lp←IO.getEnv "H3_ACTUAL_CAP_LEAN_PATH"|stop "missing actual native path"
  searchPathRef.set ((lp.splitOn ":").map System.FilePath.mk)
  let imports:Array Import:=#[{module:=nm gridParent}]
  let orig←importModules imports {} 0 (loadExts:=false)
  let old←lookup orig (nm officialTheorem)
  let (md,reg)←readModuleData ⟨pureFile⟩
  let keep:Array CompactedRegion:=#[reg]
  let raw:Std.HashMap Name ConstantInfo:=md.constants.foldl (fun m ci=>m.insert ci.name ci) {}
  let mut todo:List Name:=[nm (ps++"actual_paid_grid_at_exact_rank"),nm (ps++"exact_box_outside_actual_paid")]
  let mut seen:NameSet:={}
  let mut add:Std.HashMap Name ConstantInfo:={}
  let mut plan:Array String:=#[]
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if seen.contains n then continue
    seen:=seen.insert n
    if (orig.toKernelEnv.find? n).isSome then continue
    let some ci:=raw[n]?|stop s!"previously exact pure rank-box dependency absent {n}"
    if ci.isUnsafe||ci.isPartial||ci.getUsedConstantsAsSet.contains (nm "sorryAx") then stop s!"invalid pure original {n}"
    match ci with
    |.axiomInfo _|.quotInfo _=>stop s!"new axiom forbidden {n}"
    |.inductInfo x=>todo:=x.all++x.ctors++todo
    |.ctorInfo x=>todo:=x.induct::todo
    |.recInfo x=>todo:=x.all++todo
    |_=>pure ()
    add:=add.insert n ci;plan:=plan.push n.toString
    todo:=ci.getUsedConstantsAsSet.toList++todo
  IO.FS.writeFile (outFile++".pure-selected.txt") (String.intercalate "\n" plan.toList++"\n")
  let fresh←Lean.Environment.replay add (orig.setMainModule (nm outModule))
  let mut cs:Array ConstantInfo:=#[]
  for (n,ci) in add.toList do
    let got←lookup fresh n
    unless ci.levelParams==got.levelParams&&ci.type==got.type&&ci.value? (allowOpaque:=true)==got.value? (allowOpaque:=true) do stop "changed exact old pure rank-box proof"
    cs:=cs.push got
  let (endEnv,new)←install fresh officialModule officialTheorem
  cs:=cs++new
  let old2←lookup endEnv old.name
  unless old2.type==old.type&&old2.value? (allowOpaque:=true)==old.value? (allowOpaque:=true) do stop "official original proof body changed"
  let mut todo:List Name:=[nm (ours++"exactCurrent"),nm (ours++"all_true_paid_rank_tops_have_their_actual_original_need")]
  let mut visited:NameSet:={}
  let mut axioms:NameSet:={}
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if visited.contains n then continue
    visited:=visited.insert n
    let ci←lookup endEnv n
    match ci with
    |.axiomInfo _=>axioms:=axioms.insert n
    |.inductInfo x=>todo:=x.ctors++todo
    |_=>pure ()
    todo:=ci.getUsedConstantsAsSet.toList++todo
  let ax:=axioms.toList
  unless ax.all (fun n=>n==nm "propext"||n==nm "Classical.choice"||n==nm "Quot.sound") do stop s!"unexpected actual transitive axiom {ax}"
  IO.println s!"ACTUAL_CURRENT_NATIVE_BOX_ROOT_TRANSITIVE_AXIOMS {ax}; visited={visited.toList.length}"
  let md:ModuleData:={isModule:=false,imports:=imports,constNames:=cs.map (·.name),constants:=cs,extraConstNames:=#[],entries:=#[]}
  saveModuleData ⟨outFile⟩ (nm outModule) md
  IO.println s!"ACTUAL_CURRENT_NATIVE_BOX_CANDIDATE_RAW_CHECKED {outModule}; declarations={cs.size}; retained compacted regions={keep.size}; no official cut without verified true residual"
SRC_4
cat > "$M.lean" <<'PURE_PROOF'
import Lean
namespace H3ActualTwoLiteNativeRankBoxAlgebraDec28
abbrev Pred:=Nat→Nat→Nat→Prop
abbrev N3:=Nat→Nat→Nat→Nat
abbrev Grid:=Nat→Nat→Nat→Nat→Prop
def Paid (L:Nat→Nat→Nat)(rankC:N3)(ready:Nat→Nat→Nat→Bool):Pred :=
 fun a b r=>L a b≤rankC a b r ∧ ready a b (rankC a b r-L a b)=true
def Box (N B:Pred):Prop:=∀a b r,B a b r→N a b r
def Remaining (paid B:Pred):Pred:=fun a b r=>B a b r∧¬paid a b r

/-- Exact rank transport only, with the actual geometric theorem supplied
    and no false assumption of a width bound. -/
theorem actual_paid_grid_at_exact_rank
 (L:Nat→Nat→Nat)(rankC expected:N3)(ready:Nat→Nat→Nat→Bool)(G:Grid)
 (physical:∀a b t, ready a b t=true→G a b (L a b+t) (expected a b (L a b+t)))
 (a b r:Nat)(top:expected a b (rankC a b r)=r)(h:Paid L rankC ready a b r):
 G a b (rankC a b r) r := by
 have z:=physical a b (rankC a b r-L a b) h.2
 rw [Nat.add_sub_of_le h.1] at z
 rw [top] at z
 exact z

/-- A proof of the whole true Need, including all native guards as function
    arguments, is required for every removed point. -/
theorem exact_box_outside_actual_paid
 (N B paid:Pred)(physical:∀a b r,paid a b r→N a b r):
 Box N B↔Box N (Remaining paid B) := by
 constructor
 · intro h a b r p
   exact h a b r p.1
 · intro h a b r p
   by_cases yes:paid a b r
   · exact physical a b r yes
   · exact h a b r ⟨p,yes⟩

#print axioms actual_paid_grid_at_exact_rank
#print axioms exact_box_outside_actual_paid
end H3ActualTwoLiteNativeRankBoxAlgebraDec28
PURE_PROOF
cat > Audit.lean <<'PURE_AUDIT'
import H3ActualTwoLiteNativeRankBoxAlgebraDec28
open H3ActualTwoLiteNativeRankBoxAlgebraDec28
example (L:Nat→Nat→Nat)(rankC expected:N3)(ready:Nat→Nat→Nat→Bool)(G:Grid)
 (physical:∀a b t, ready a b t=true→G a b (L a b+t) (expected a b (L a b+t)))
 (a b r:Nat)(top:expected a b (rankC a b r)=r)(h:Paid L rankC ready a b r):
 G a b (rankC a b r) r := actual_paid_grid_at_exact_rank L rankC expected ready G physical a b r top h
example (N B paid:Pred)(physical:∀a b r,paid a b r→N a b r):
 Box N B↔Box N (Remaining paid B) := exact_box_outside_actual_paid N B paid physical
#check @actual_paid_grid_at_exact_rank
#check @exact_box_outside_actual_paid
#print axioms actual_paid_grid_at_exact_rank
#print axioms exact_box_outside_actual_paid
PURE_AUDIT

# Independently test all corrected generators before any native-parent restore.
set +e
fail=0
: > strict-generator-status.log
for n in KernelAttachActualPureCapsToSelectedVerifiedEighthDec28R3 AuditActualSelectedVerifiedEighthWithExactlyOriginalFA949FB5618RawDec28R2 KernelAttachActualCompleteCanonicalReadyAndOriginalCoreToExistingTwoLite40GridOnActualNativeDec28R3 AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28 KernelAttachActualOriginalTwoLitePaidToThreeUnchangedFiniteNativeBoxGuardsDec28R2;do
 /usr/bin/time -f 'strict_s=%e peak_rss_kib=%M exit=%x' -o "$n.metrics" timeout 120 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false "$n.lean" 2>&1|tee "$n.strict.log"
 status=${PIPESTATUS[0]}
 printf '%s STRICT_EXIT=%s\n' "$n" "$status"|tee -a strict-generator-status.log
 if ((status!=0));then fail=1;fi
done
set -e
/usr/bin/time -f 'pure_strict_s=%e peak_rss_kib=%M exit=%x' -o strict.metrics timeout 90 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$M.olean" "$M.lean" 2>&1|tee strict.log
/usr/bin/time -f 'pure_type_s=%e peak_rss_kib=%M exit=%x' -o type.metrics timeout 75 lean -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false Audit.lean 2>&1|tee type-axioms.log
python3 - <<'PYTHON'
import re,json
s=open('type-axioms.log').read()
expected={'H3ActualTwoLiteNativeRankBoxAlgebraDec28.actual_paid_grid_at_exact_rank','H3ActualTwoLiteNativeRankBoxAlgebraDec28.exact_box_outside_actual_paid'}
allow={'propext','Classical.choice','Quot.sound'}
actual={}
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s,re.S):
 n=m.group(1)
 if n not in expected: continue
 raw=m.group(3) or ''
 a={i.strip() for i in raw.split(',') if i.strip()}
 assert a<=allow,(n,a-allow)
 actual[n]=sorted(a)
assert set(actual)==expected,(set(actual),expected)
open('type-axioms.json','w').write(json.dumps(actual,indent=2)+'\n')
PYTHON
/usr/bin/time -f 'pure_K_s=%e peak_rss_kib=%M exit=%x' -o kernel.metrics timeout 90 leanchecker -v "$M" 2>&1|tee kernel.log
grep -Fx "replaying $M" kernel.log
if grep -nE '(^|[[:space:]])(error:|warning:|PANIC|sorryAx)' strict.log type-axioms.log kernel.log;then exit 5;fi
printf 'CI_PURE_ORIGINAL_TWOLITE_RANK_AND_NATIVE_BOX_ALGEBRA=accepted; exact_types=2; standard3_only; independent_K; actual_geometry_and_original_rank_top_supply_required; no_cut\n'|tee acceptance.log
files=("$M.lean" "$M.olean" Audit.lean strict.log type-axioms.log type-axioms.json kernel.log strict.metrics type.metrics kernel.metrics acceptance.log fixed-pins.log lean.version runtime-check.log standard-check.log KernelAttachActualPureCapsToSelectedVerifiedEighthDec28R3.lean KernelAttachActualPureCapsToSelectedVerifiedEighthDec28R3.strict.log KernelAttachActualPureCapsToSelectedVerifiedEighthDec28R3.metrics AuditActualSelectedVerifiedEighthWithExactlyOriginalFA949FB5618RawDec28R2.lean AuditActualSelectedVerifiedEighthWithExactlyOriginalFA949FB5618RawDec28R2.strict.log AuditActualSelectedVerifiedEighthWithExactlyOriginalFA949FB5618RawDec28R2.metrics KernelAttachActualCompleteCanonicalReadyAndOriginalCoreToExistingTwoLite40GridOnActualNativeDec28R3.lean KernelAttachActualCompleteCanonicalReadyAndOriginalCoreToExistingTwoLite40GridOnActualNativeDec28R3.strict.log KernelAttachActualCompleteCanonicalReadyAndOriginalCoreToExistingTwoLite40GridOnActualNativeDec28R3.metrics AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28.lean AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28.strict.log AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28.metrics KernelAttachActualOriginalTwoLitePaidToThreeUnchangedFiniteNativeBoxGuardsDec28R2.lean KernelAttachActualOriginalTwoLitePaidToThreeUnchangedFiniteNativeBoxGuardsDec28R2.strict.log KernelAttachActualOriginalTwoLitePaidToThreeUnchangedFiniteNativeBoxGuardsDec28R2.metrics strict-generator-status.log)
sha256sum "${files[@]}" > SHA256SUMS;sha256sum -c SHA256SUMS
A=H3-Actual-Original-TwoLite-Rank-Box-Algebra-And-Independent-Exact-Native-Generator-Strict-Receipts-Dec28R2.tar.xz
tar -cJf "$A" -- "${files[@]}" SHA256SUMS;emit_verified_return "$A" "$A"
if ((fail!=0));then exit 14;fi
