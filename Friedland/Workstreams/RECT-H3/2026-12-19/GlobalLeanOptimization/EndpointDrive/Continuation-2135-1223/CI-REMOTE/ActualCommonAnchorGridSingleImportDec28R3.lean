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
namespace H3ExactExistingFlexIntervalGridDirectDec28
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
  let checkName:=nm (ns++"actual_Flex40_complete_interval_bool_iff_the_exact_original_geometry_dec28")
  let gridName:=nm (ns++"Flex40.grid")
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
  let name:=nm (ns++"actual_unconditional_Flex40_grid_at_every_original_complete_interval_ready_dec28")
  checkDecl env {name:=name,levelParams:=[],type:=conty,value:=conpf}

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
end H3ExactExistingFlexIntervalGridDirectDec28
namespace H3BroadTwoLiteDischargeActualFluxDec28
def stop {α:Type}(s:String):IO α:=throw (IO.userError s)
def nm(s:String):Name:=s.toName
def c(s:String):Expr:=mkConst (nm s)
def ye:="RectangularH3.Backwards107.YearEnd."
def pp:="RectangularH3.EarlyTransport46."
def oldCond:=nm (ye++"actual_original_broad_ready_with_exact_native_existing_flux_and_ruler_terms_dec28")
def fluxName:=nm "RectangularH3.V24Central.fluxBox"
def outputName:=nm (ye++"actual_original_broad_scalar_certificate_implies_canonical_ready_consuming_the_original_V24_fluxBox_no_width_dec28")
def lookup (env:Environment)(n:Name):IO ConstantInfo:=do
  let some ci:=env.toKernelEnv.find? n|stop s!"missing exact previously accepted native declaration {n}"
  pure ci
def appliedType (env:Environment)(n:Name)(args:Array Expr):IO Expr:=do
  let ci←lookup env n
  unless ci.levelParams.isEmpty do stop s!"unexpected mathematical universes {n}"
  let mut t:=ci.type
  for v in args do
    let .forallE _ _ body _:=t.headBeta|stop s!"short original mathematical constant type {n}"
    t:=body.instantiate1 v
  pure t
partial def headZeta (t:Expr):Expr:=
  match t.headBeta with
  |.letE _ _ val body _=>headZeta (body.instantiate1 val)
  |x=>x
def defBody (env:Environment)(t:Expr):IO Expr:=do
  let e:=t.headBeta
  let .const n ls:=e.getAppFn|stop s!"not constant {e}"
  unless ls.isEmpty do stop "original numeric definition unexpectedly polymorphic"
  let ci←lookup env n
  let .defnInfo d:=ci|stop "exact native numeric definition expected"
  pure ((mkAppN d.value e.getAppArgs).headBeta)
def andProj (ty proof:Expr)(right:Bool):IO (Expr×Expr):=do
  let t:=headZeta ty
  unless t.getAppFn.isConstOf (nm "And")&&t.getAppNumArgs==2 do stop s!"actual original scalar conjunction shape {t}"
  let a:=t.getAppArgs[0]!;let b:=t.getAppArgs[1]!
  pure (if right then (b,mkApp3 (c "And.right") a b proof) else (a,mkApp3 (c "And.left") a b proof))
def closedNatLt (a b:Nat):Expr:=
 let at0:=mkNatLit a;let bt0:=mkNatLit b
 let prop:=mkApp2 (c "Nat.lt") at0 bt0
 let inst:=mkApp2 (c "Nat.decLt") at0 bt0
 let rfl:=mkApp2 (mkConst (nm "Eq.refl") [Level.succ Level.zero]) (c "Bool") (c "Bool.true")
 mkApp3 (c "of_decide_eq_true") prop inst rfl
def reflNat (a:Expr):Expr:=mkApp2 (mkConst (nm "Eq.refl") [Level.succ Level.zero]) (c "Nat") a

def actualBoundApplication (env:Environment)(name:Name)(a R ap nz i:Expr):IO (Expr×Expr):=do
  let ci←lookup env name
  unless ci.levelParams.isEmpty do stop "unexpected bound theorem levels"
  let mut t:=ci.type
  let mut f:=mkConst name
  for _ in [:10] do
    let .forallE bn domain body bi:=t.headBeta | return (f,t)
    let v←
      if bn.toString=="a" then pure a
      else if bn.toString=="R" || bn.toString=="r" then pure R
      else if bi.isInstImplicit && domain.getAppFn.isConstOf (nm "NeZero") then pure nz
      else if domain.getAppFn.isConstOf (nm "Fin") then pure i
      else if bn.toString=="ha" || bn.toString=="h" || bn.toString=="ap" then pure ap
      else stop s!"unexpected actual original bound theorem binder {name} {bn} {domain}"
    f:=mkApp f v;t:=body.instantiate1 v
  stop "actual bound theorem binder limit"

def consume (env:Environment):IO (Environment×ConstantInfo):=do
  let ci←lookup env oldCond
  let .forallE a aTy t aBi:=ci.type|stop "certificate a"
  let .forallE b bTy t bBi:=t|stop "certificate b"
  let .forallE n nTy t nBi:=t|stop "certificate t"
  let .forallE cap capTy t capBi:=t|stop "certificate A"
  let .forallE hn hTy _ hBi:=t|stop "certificate input"
  let aV:=mkBVar 4;let bV:=mkBVar 3;let tV:=mkBVar 2;let AV:=mkBVar 1
  -- Extract actual closed-in-binders c,r,m,dLo,dHi,sig from the exact accepted
  -- scalar certificate definition, rather than reconstructing any notation.
  let certExpr:=hTy.liftLooseBVars 0 1
  let mut body←defBody env certExpr
  let mut vals:Array Expr:=#[]
  for _ in [:6] do
    let .letE _ _ value rest _:=body|stop "actual broad certificate six native numeric lets changed"
    vals:=vals.push value;body:=rest.instantiate1 value
  let cV:=vals[0]!;let rV:=vals[1]!;let sig:=vals[5]!
  let mut certFields:Array Expr:=#[]
  let mut ty:=body
  let mut pf:=mkBVar 0
  for _ in [:7] do
    let (_,left)←andProj ty pf false
    let (nextTy,nextPf)←andProj ty pf true
    certFields:=certFields.push left;ty:=nextTy;pf:=nextPf
  let ap:=mkAppN (c "Nat.lt_of_lt_of_le") #[mkNatLit 0,mkNatLit 13,aV,closedNatLt 0 13,certFields[0]!]
  let ne:=mkApp3 (c "Nat.ne_of_gt") aV (mkNatLit 0) ap
  let flax:=#[aV,bV,tV,cV,rV,sig,AV]
  let ft←appliedType env fluxName flax
  let .forallE _ instTy _ _:=ft|stop "actual original V24Flux NeZero binder missing"
  unless instTy.getAppFn.isConstOf (nm "NeZero") do stop "unexpected original V24Flux instance type"
  let nz:=mkAppN (mkConst (nm "NeZero.mk") [Level.zero]) (instTy.getAppArgs.push ne)
  let ownerName:=nm (pp++"balanced_owner_bounds100")
  let pairName:=nm (pp++"balanced_owner_pair_expr100")
  let i:=mkBVar 0
  let finTy:=mkApp (c "Fin") aV
  let (ownerAt,_)←actualBoundApplication env ownerName (aV.liftLooseBVars 0 1) (rV.liftLooseBVars 0 1) (ap.liftLooseBVars 0 1) (nz.liftLooseBVars 0 1) i
  let ownerPf:=mkLambda (nm "i") BinderInfo.default finTy ownerAt
  let (sgAt,sgTy)←actualBoundApplication env ownerName (aV.liftLooseBVars 0 1) (sig.liftLooseBVars 0 1) (ap.liftLooseBVars 0 1) (nz.liftLooseBVars 0 1) i
  let (_,sgUpper)←andProj sgTy sgAt true
  let sgPf:=mkLambda (nm "i") BinderInfo.default finTy sgUpper
  let (pairAt,_)←actualBoundApplication env pairName (aV.liftLooseBVars 0 1) (rV.liftLooseBVars 0 1) (ap.liftLooseBVars 0 1) (nz.liftLooseBVars 0 1) i
  let pairPf:=mkLambda (nm "i") BinderInfo.default finTy pairAt
  -- Original V24Flux.fluxBox has no extra width and exact ordered premises:
  -- ha, hb, c equation, rank equation, slack equation, mlo, mhi, hA, small, enough.
  let fluxArgs:=flax++#[nz,certFields[0]!,certFields[1]!,reflNat cV,reflNat rV,reflNat sig,
    certFields[2]!,certFields[3]!,certFields[4]!,certFields[5]!,certFields[6]!]
  let actualFlux:=mkAppN (mkConst fluxName) fluxArgs
  let args:=#[aV,bV,tV,AV,mkBVar 0,ownerPf,sgPf,pairPf,actualFlux]
  let proof:=mkAppN (mkConst oldCond) args
  let typ←appliedType env oldCond args
  let finalTy:=mkForall a aBi aTy (mkForall b bBi bTy (mkForall n nBi nTy (mkForall cap capBi capTy (mkForall hn hBi hTy typ))))
  let finalPf:=mkLambda a aBi aTy (mkLambda b bBi bTy (mkLambda n nBi nTy (mkLambda cap capBi capTy (mkLambda hn hBi hTy proof))))
  let env2←match env.addDeclCore 0 0 (.thmDecl {name:=outputName,levelParams:=[],type:=finalTy,value:=finalPf}) none (doCheck:=true) with
    |.ok e=>pure e
    |.error ex=>stop (←(ex.toMessageData {}).toString)
  let result←lookup env2 outputName
  IO.println "ACTUAL_ORIGINAL_V24_FLUX_AND_RULER_SUPPLIES_DISCHARGED; broad certificate only; stock doCheck=true; no unproved owner/flux premise retained"
  pure (env2,result)
end H3BroadTwoLiteDischargeActualFluxDec28

/- Append after the independently strict-checked original
   H3BroadTwoLiteDischargeActualFluxDec28 namespace. No importModules/main.
   Only after exact original flux/ruler and canonical Grid proof exist. -/
namespace H3ActualBroadFluxAndExistingGridSameProcessDec28
open Lean H3BroadTwoLiteDischargeActualFluxDec28

def originalRequiredRoots : List Name := [
 nm "RectangularH3.V24Central.fluxBox",
 nm "RectangularH3.EarlyTransport46.balanced_owner_bounds100",
 nm "RectangularH3.EarlyTransport46.balanced_owner_pair_expr100",
 oldCond]

def actualCanonicalGridName:=nm (ye++"actual_unconditional_TwoLite40_grid_at_every_original_complete_canonical_ready_dec28")
def finalBroadGridName:=nm (ye++"actual_original_broad_scalar_certificate_grids_using_exact_native_flux_ruler_and_existing_TwoLite40_geometry_dec28")

def broadGridFromSameNativeProcess (start:Environment):IO (Environment×Array ConstantInfo):=do
  let (env,ready)←H3BroadTwoLiteDischargeActualFluxDec28.consume start
  let oldGrid←lookup env actualCanonicalGridName
  let .forallE a aty t abi:=ready.type|stop "actual broad axis1 type"
  let .forallE b bty t bbi:=t|stop "actual broad axis2 type"
  let .forallE n nty t nbi:=t|stop "actual broad offset type"
  let .forallE A Aty t Abi:=t|stop "actual broad exact integer bound type"
  let .forallE h hty _ hbi:=t|stop "actual broad exact certificate type"
  let aV:=mkBVar 4;let bV:=mkBVar 3;let tV:=mkBVar 2
  let args:=#[aV,bV,tV,mkBVar 1,mkBVar 0]
  let readyPf:=mkAppN (mkConst ready.name) args
  let gridArgs:=#[aV,bV,tV,readyPf]
  let actualGridTy←appliedType env oldGrid.name gridArgs
  let gridPf:=mkAppN (mkConst oldGrid.name) gridArgs
  let typ:=mkForall a abi aty (mkForall b bbi bty (mkForall n nbi nty
    (mkForall A Abi Aty (mkForall h hbi hty actualGridTy))))
  let value:=mkLambda a abi aty (mkLambda b bbi bty (mkLambda n nbi nty
    (mkLambda A Abi Aty (mkLambda h hbi hty gridPf))))
  let endEnv←match env.addDeclCore 0 0
    (.thmDecl {name:=finalBroadGridName,levelParams:=[],type:=typ,value:=value}) none (doCheck:=true) with
    | .ok e=>pure e
    | .error ex=>stop (←(ex.toMessageData {}).toString)
  let result←lookup endEnv finalBroadGridName
  let prior←lookup endEnv oldGrid.name
  unless prior.type==oldGrid.type && prior.value? (allowOpaque:=true)==oldGrid.value? (allowOpaque:=true) do
    stop "actual accepted canonical Grid proof changed"
  IO.println s!"ACTUAL_EXISTING_NATIVE_V24FLUX_RULER_AND_TWOLITE_GRID_FULLY_CONSUMED {result.name}; only scalar certificate hypothesis; no width assumption"
  pure (endEnv,#[ready,result])
end H3ActualBroadFluxAndExistingGridSameProcessDec28

namespace H3ActualCommonAnchorSingleImportDec28
open H3ExactExistingTwoLiteGridDirectDec28

def flexRoot := nm (ns++"actual_Flex40_complete_interval_bool_iff_the_exact_original_geometry_dec28")
def canonicalRoot := nm (ns++"actual_TwoLite_ready_iff_original_true_geometry_and_complete_flow_dec28")
def coreRoot := nm (ns++"actual_original_core_and_seats_pass_the_broader_TwoLite_canonical_check_dec28")
def conditionalRoot := nm (ns++"actual_original_broad_ready_with_exact_native_existing_flux_and_ruler_terms_dec28")

def replayNeeded (env:Environment) (raw:Std.HashMap Name (Array ConstantInfo)) (roots:List Name):
    IO (Environment×Array ConstantInfo) := do
  let mut todo:=roots
  let mut seen:NameSet:={}
  let mut add:Std.HashMap Name ConstantInfo:={}
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if seen.contains n then continue
    seen:=seen.insert n
    if let some existing:=env.toKernelEnv.find? n then
      for v in (raw[n]?).getD #[] do
        -- Existing exact old physical terms are never regenerated or replaced.
        -- Donor proof terms must have the original type; definition/opaque
        -- bodies are checked literally, as are duplicate new donor proofs.
        unless existing.type==v.type && existing.levelParams==v.levelParams do
          stop s!"old exact common-anchor declaration type changed {n}"
        match existing,v with
        | .defnInfo x,.defnInfo y=>unless x.value==y.value do stop s!"old exact definition body changed {n}"
        | .opaqueInfo x,.opaqueInfo y=>unless x.value==y.value do stop s!"old exact opaque body changed {n}"
        | .thmInfo x,.thmInfo y=>unless x.value==y.value do stop s!"old exact theorem body changed {n}"
        | _,_=>pure ()
      continue
    let candidates:=(raw[n]?).getD #[]
    if candidates.isEmpty then stop s!"missing exact accepted new common-anchor dependency {n}"
    let ci:=candidates[0]!
    for x in candidates do
      unless sameExact ci x do stop s!"different exact donor values {n}"
    if ci.isUnsafe || ci.isPartial || ci.getUsedConstantsAsSet.contains (nm "sorryAx") then
      stop s!"unsafe/sorry donor forbidden {n}"
    match ci with
    | .axiomInfo _ | .quotInfo _=>stop s!"new axiom forbidden {n}"
    | .inductInfo i=>todo:=i.all++i.ctors++todo
    | .ctorInfo x=>todo:=x.induct::todo
    | .recInfo x=>todo:=x.all++todo
    | _=>pure ()
    add:=add.insert n ci
    todo:=ci.getUsedConstantsAsSet.toList++todo
  let fresh←Lean.Environment.replay add env
  let mut cs:Array ConstantInfo:=#[]
  for (n,ci) in add.toList do
    let got←lookup fresh n
    unless sameExact ci got do stop s!"stock replay changed exact accepted body {n}"
    cs:=cs.push got
  IO.println s!"ACTUAL_SELECTED_ACCEPTED_DONORS_STOCK_KERNEL_REPLAY roots={roots} count={cs.size}"
  pure (fresh,cs)

def flexModule := "ActualCommonAnchorNativeFlexGridDec28"
def twoModule := "ActualCommonAnchorNativeTwoLiteGridDec28"
def broadModule := "ActualCommonAnchorNativeBroadGridDec28"

def consumeStage (env:Environment) (stage:String):IO (Environment×Array ConstantInfo) := do
  if stage==flexModule then
    let (e,p)←H3ExactExistingFlexIntervalGridDirectDec28.consume env
    return (e,#[p])
  if stage==twoModule then
    let (e,p)←H3ExactExistingTwoLiteGridDirectDec28.consume env
    let (e,p2)←H3ExactExistingTwoLiteGridDirectDec28.consumeStrong e p
    return (e,#[p,p2])
  if stage==broadModule then
    return ←H3ActualBroadFluxAndExistingGridSameProcessDec28.broadGridFromSameNativeProcess env
  stop s!"unknown exact physical stage {stage}"

def saveStage (imports:Array Import) (outdir stage:String) (cs:Array ConstantInfo) : IO Unit := do
  let path:=outdir++"/"++stage++".olean"
  let md:ModuleData:={isModule:=false,imports:=imports,constNames:=cs.map (·.name),constants:=cs,extraConstNames:=#[],entries:=#[]}
  saveModuleData ⟨path⟩ (nm stage) md
  IO.println s!"ACTUAL_CUMULATIVE_STAGE_RAW_WRITTEN {stage} {cs.size}; independent type and K still required"

end H3ActualCommonAnchorSingleImportDec28
open H3ActualCommonAnchorSingleImportDec28 H3ExactExistingTwoLiteGridDirectDec28

public unsafe def main (args:List String):IO Unit:=do
  let [donorFile,outdir]:=args | stop "exact accepted donor list and separate stage raw output directory required"
  initSearchPath (←findSysroot)
  let some lp←IO.getEnv "H3_ACTUAL_COMMON_ANCHOR_PATH" | stop "missing exact common anchor path"
  searchPathRef.set ((lp.splitOn ":").map System.FilePath.mk)
  -- Three verified original physical modules, one import only, same
  -- actual Latest267 anchor. Never import the later full native official.
  let imports:Array Import:=#[{module:=nm "Flex40"},{module:=nm "TwoLite40"},{module:=nm "V24Flux"}]
  IO.eprintln "ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_START"
  let orig←importModules imports {} 0 (loadExts:=false)
  IO.eprintln "ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_DONE"
  let geomNames:= [nm (ns++"Flex40.grid"), nm (ns++"TwoLite40.grid"),
    nm "RectangularH3.V24Central.fluxBox",
    nm "RectangularH3.EarlyTransport46.balanced_owner_bounds100",
    nm "RectangularH3.EarlyTransport46.balanced_owner_pair_expr100"]
  let mut raw:Std.HashMap Name (Array ConstantInfo):={}
  let mut keep:Array CompactedRegion:=#[]
  for f in ((←IO.FS.readFile donorFile).splitOn "\n").filter (!·.isEmpty) do
    let (md,region)←readModuleData ⟨f⟩
    keep:=keep.push region
    for ci in md.constants do
      raw:=raw.insert ci.name (((raw[ci.name]?).getD #[]).push ci)
  IO.println s!"ACTUAL_EXACT_ACCEPTED_DONOR_REGIONS {keep.size}"
  let stageList:List (String×List Name):=[
    (flexModule,[flexRoot]),(twoModule,[canonicalRoot,coreRoot]),(broadModule,[conditionalRoot])]
  let mut current:=orig.setMainModule (nm "H3CommonAnchorActualThreePhysicalGridProofsDec28")
  let mut cs:Array ConstantInfo:=#[]
  let mut succeeded:Array String:=#[]
  for (stage,roots) in stageList do
    try
      let (fresh,added)←replayNeeded current raw roots
      let (e,proofs)←consumeStage fresh stage
      for n in geomNames do
        let old←lookup orig n
        let actual←lookup e n
        unless sameExact old actual do stop s!"actual old original geometry changed {n}"
      std3 e (proofs.toList.map (·.name))
      IO.println s!"ACTUAL_STAGE_ROOTS_STANDARD3 {stage} {proofs.toList.map (·.name)}"
      let cumulative:=cs++added++proofs
      saveStage imports outdir stage cumulative
      current:=e;cs:=cumulative;succeeded:=succeeded.push stage
      IO.FS.writeFile (outdir++"/successful-doCheck-stages.txt") (String.intercalate "\n" succeeded.toList++"\n")
    catch ex =>
      IO.eprintln s!"ACTUAL_STAGE_FAILED_NO_CLAIM {stage}: {ex}"
  if succeeded.isEmpty then stop "no successful physical proof stage"
