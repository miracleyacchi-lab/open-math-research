import Lean.Environment
open Lean
/-- Literal raw instance data comparison only; no project module import,
    no declaration reconstruction or actual kernel check. -/
def findDef (cs : Array ConstantInfo) (n : Name) : IO DefinitionVal := do
  let some c := cs.find? (fun c => c.name == n) |
    throw (IO.userError s!"missing instance {n}")
  let .defnInfo d := c | throw (IO.userError s!"not a def {n}")
  return d
def cmp (a b : DefinitionVal) : IO Unit := do
  IO.println s!"INSTANCE {a.name} vs {b.name}"
  IO.println s!"TYPE A {a.type}"
  IO.println s!"TYPE B {b.type}"
  IO.println s!"LEVELS {(a.levelParams == b.levelParams)} TYPE {(a.type == b.type)} VALUE {(a.value == b.value)}"
def main (args : List String) : IO Unit := do
  let [cy,sh,lo] := args | throw (IO.userError "exact prior Cycle703 Sharp699 Low690 paths")
  let (cm,cr) ← readModuleData ⟨cy⟩
  let (sm,sr) ← readModuleData ⟨sh⟩
  let (lm,lr) ← readModuleData ⟨lo⟩
  let _keep := [cr,sr,lr]
  for p in ["instFintypeHighOff2227OfDecidableEq","instFintypeHighRealRows2227OfDecidableEq","instDecidableEqHighRealRows2227"] do
    let a ← findDef cm.constants ((p++"_cycle703").toName)
    let b ← findDef sm.constants ((p++"_sharp699").toName)
    cmp a b
    if p == "instDecidableEqHighRealRows2227" then
      let c ← findDef lm.constants ((p++"_low690").toName)
      cmp a c
