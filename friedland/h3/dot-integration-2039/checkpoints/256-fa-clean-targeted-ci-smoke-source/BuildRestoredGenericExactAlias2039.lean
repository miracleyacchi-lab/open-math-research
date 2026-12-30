import Lean.Environment
import Lean.Util.CollectAxioms
import Lean.CoreM
open Lean

/-! SOURCE ONLY: exact kernel-generated alias in the independently restored
    generic C import environment. Copy the original raw type/level parameters
    AS IS, and use only the exact original theorem constant as the new proof.
    No namespace registration, typeclass inference, or original proof replay. -/
def rootName : Name := `RectangularH3.FA2039S.grid_of_actual_receiver_witnesses2039
def aliasName : Name := `DotRestoredFA1335GenericExactAlias2039
def aliasModule : Name := `RestoredFA1335GenericChainSmokeV22039

def checkedAlias (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 1500000000 500000 d none (doCheck:=true) with
  | .ok e => return e
  | .error k =>
    let reason := match k with
      | .unknownConstant _ n => s!"unknownConstant {n}"
      | .alreadyDeclared _ n => s!"alreadyDeclared {n}"
      | .declTypeMismatch _ _ _ => "declTypeMismatch"
      | .declHasMVars _ n _ => s!"declHasMVars {n}"
      | .declHasFVars _ n _ => s!"declHasFVars {n}"
      | .funExpected _ _ _ => "funExpected"
      | .typeExpected _ _ _ => "typeExpected"
      | .letTypeMismatch _ _ n _ _ => s!"letTypeMismatch {n}"
      | .exprTypeMismatch _ _ _ _ => "exprTypeMismatch"
      | .appTypeMismatch _ _ _ _ _ => "appTypeMismatch"
      | .invalidProj _ _ _ => "invalidProj"
      | .thmTypeIsNotProp _ n _ => s!"thmTypeIsNotProp {n}"
      | .other msg => s!"other: {msg}"
      | .deterministicTimeout => "deterministicTimeout"
      | .excessiveMemory => "excessiveMemory"
      | .deepRecursion => "deepRecursion"
      | .interrupted => "interrupted"
    throw (IO.userError s!"alias kernel exception ctorIdx={k.ctorIdx}: {reason}")

def auditAxioms (e : Environment) (n : Name) : IO Unit := do
  let (ax,_) ← (collectAxioms n : CoreM (Array Name)).toIO
    {fileName:="BuildRestoredGenericExactAlias2039.lean",fileMap:=default,maxHeartbeats:=0,maxRecDepth:=400000}
    {env:=e}
  for a in ax do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do
      throw (IO.userError s!"unapproved axiom {a}")
  IO.println s!"AXIOMS {n} {ax}"

def main (args : List String) : IO Unit := do
  let [rawFile] := args | throw (IO.userError "need exact restored C object path")
  let (m,region) ← readModuleData ⟨rawFile⟩
  let mut orig : Option ConstantInfo := none
  for ci in m.constants do
    if ci.name == rootName then orig := some ci
  let _keep := region
  let some (.thmInfo raw) := orig | throw (IO.userError "original exact raw theorem absent")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module:=`SelectedActualFA1335GenericGeometryC2039}] {} 0 (leakEnv:=true) (loadExts:=false)
  let some (.thmInfo actual) := base.find? rootName | throw (IO.userError "actual restored import theorem absent")
  unless actual.levelParams == raw.levelParams && actual.type == raw.type && actual.value == raw.value do
    throw (IO.userError "actual restored original theorem not literal raw identity")
  if base.contains aliasName then throw (IO.userError "alias already exists")
  IO.println s!"RESTORED ORIGINAL LITERAL RAW LEVEL/TYPE/VALUE PASS {rootName}"
  let proof := Expr.const rootName (raw.levelParams.map Level.param)
  let d : Declaration := .thmDecl {name:=aliasName,levelParams:=raw.levelParams,type:=raw.type,value:=proof}
  let e ← checkedAlias (base.setMainModule aliasModule) d
  let some (.thmInfo outAlias) := e.find? aliasName | throw (IO.userError "checked alias missing")
  unless outAlias.levelParams == raw.levelParams && outAlias.type == raw.type && outAlias.value == proof do
    throw (IO.userError "checked alias literal type/proof-constant mismatch")
  IO.println s!"EXACT GENERATED ALIAS LITERAL LEVEL/TYPE PASS {aliasName}; proof exact original Const only"
  auditAxioms e rootName
  auditAxioms e aliasName
  writeModule e ⟨aliasModule.toString++".olean"⟩ false
  IO.println "GENERATED EXACT TYPE ALIAS SAVED; independent K and raw readback mandatory"
