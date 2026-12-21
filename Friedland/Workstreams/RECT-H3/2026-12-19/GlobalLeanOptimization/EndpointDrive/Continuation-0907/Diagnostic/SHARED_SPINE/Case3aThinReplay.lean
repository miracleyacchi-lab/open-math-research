module
import Lean.Environment
import Lean.Util.CollectAxioms

open Lean

private abbrev ReadAudit := StateT Environment IO
private instance : MonadEnv ReadAudit where
  getEnv := get
  modifyEnv := modify

private def checkedAdd (env : Environment) (name : Name) (type value : Expr)
    (levelParams : List Name := []) : IO Environment := do
  let decl := Declaration.thmDecl { name, levelParams, type, value }
  let .ok env := env.addDeclCore 0 0 decl (cancelTk? := none) (doCheck := true)
    | throw (IO.userError s!"kernel rejected {name}")
  let (axs, _) ← (Lean.collectAxioms name : ReadAudit (Array Name)).run env
  unless axs.all (fun ax => ax == `propext || ax == `Classical.choice || ax == `Quot.sound) do
    throw (IO.userError s!"nonstandard axioms in {name}: {axs}")
  IO.println s!"{name} axioms: {axs}"
  return env

private def requireConst (env : Environment) (name : Name) : IO ConstantInfo :=
  match env.find? name with
  | some info => pure info
  | none => throw (IO.userError s!"missing constant {name}")

private def localReplay : IO Unit := do
  let moduleName := `Case3aLocalStandard0848
  let env ← Lean.importModules
    #[{module := `Case3aLocalAbstract0848}, {module := `Mathlib.Analysis.Complex.Polynomial.Basic}]
    {} (trustLevel := 0) (loadExts := false)
  let env := env.setMainModule moduleName
  let proof ← requireConst env `RectangularH3.Backwards107.case3a_local_grid_abstract_0848
  let instanceName := `Complex.isAlgClosed
  let _ ← requireConst env instanceName
  let .forallE _ _ body _ := proof.type
    | throw (IO.userError "changed proof type: missing algebraic-closure binder")
  let arg := mkConst instanceName
  let env ← checkedAdd env `RectangularH3.Backwards107.case3a_local_grid_0848
    (body.instantiate1 arg) (mkApp (mkConst proof.name (proof.levelParams.map Level.param)) arg)
    proof.levelParams
  Lean.writeModule env "obj/Case3aLocalStandard0848.olean"

private def rootReplay : IO Unit := do
  let moduleName := `OfficialCase3aHigh0848
  let env ← Lean.importModules #[{module := `Case3aRootReduction0848}, {module := `Case3aLocalStandard0848}]
    {} (trustLevel := 0) (loadExts := false)
  let env := env.setMainModule moduleName
  let reducer ← requireConst env `RectangularH3.Backwards107.official_case3a_high_reduce_0848
  let source := `RectangularH3.Backwards107.case3a_local_grid_0848
  let .forallE _ input body _ := reducer.type
    | throw (IO.userError "changed root reduction type: missing supply binder")
  unless input.getAppFn.isConstOf `RectangularH3.Backwards107.Valid do
    throw (IO.userError "expected a Valid supply")
  let supply := `RectangularH3.Backwards107.valid_shared_spine_case3a_high_0848
  let env ← checkedAdd env supply input (mkConst source)
  let arg := mkConst supply
  let env ← checkedAdd env `RectangularH3.Backwards107.official_after_case3a_high_ends_0848
    (body.instantiate1 arg) (mkApp (mkConst reducer.name (reducer.levelParams.map Level.param)) arg)
    reducer.levelParams
  Lean.writeModule env "obj/OfficialCase3aHigh0848.olean"

public def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  match args with
  | ["local"] => localReplay
  | ["root"] => rootReplay
  | _ => throw (IO.userError "expected local or root")
