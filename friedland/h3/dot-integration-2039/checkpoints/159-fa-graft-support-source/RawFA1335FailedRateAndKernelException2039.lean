import Lean.Environment
open Lean

/-! SOURCE-ONLY core-only diagnostic. Read actual rejected proof type/value
    from already accepted original object; enumerate actual kernel exception
    constructors/APIs from pinned core raw metadata. No project import or
    attempt to reprove/replay the failed declaration. -/
def main (args : List String) : IO Unit := do
  let [original,environment] := args | throw (IO.userError "expected accepted original rate chunk and pinned core Environment.olean")
  let (m,r) ← readModuleData ⟨original⟩
  let _keep := r
  let n := "RectangularH3.FAActual13352039.rateChunk240._proof_1_1".toName
  let some (.thmInfo proof) := m.constants.find? (fun c=>c.name==n) | throw (IO.userError "exact original theorem absent")
  IO.println s!"FAILED_REACHED_ORIGINAL\t{n}"
  IO.println s!"LEVELS\t{proof.levelParams}"
  IO.println s!"TYPE\t{proof.type}"
  IO.println s!"VALUE\t{proof.value}"
  for d in proof.value.getUsedConstants do IO.println s!"VALUE_DEP\t{d}"
  let (e,re) ← readModuleData ⟨environment⟩
  let _keep2 := re
  for ci in e.constants do
    let name := ci.name.toString
    if name == "Lean.Kernel.Exception" || name.startsWith "Lean.Kernel.Exception." then
      match ci with
      | .inductInfo v => IO.println s!"KERNEL_EXCEPTION_INDUCTIVE\t{name}\t{v.ctors}"
      | .ctorInfo _ => IO.println s!"KERNEL_EXCEPTION_CTOR\t{name}\t{ci.type}"
      | _ =>
        if name.endsWith "toMessageData" || name.endsWith "toString" || name.endsWith "repr" || name.endsWith "ctorIdx" then
          IO.println s!"KERNEL_EXCEPTION_API\t{name}\t{ci.type}"
