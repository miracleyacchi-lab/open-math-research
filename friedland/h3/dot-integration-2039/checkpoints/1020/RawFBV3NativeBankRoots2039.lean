import Lean.Environment
open Lean
/-- Metadata only. Never import an original project module or add a
    declaration. Exact raw definition comparisons, root types and
    dependency names for later selected-replay plan. -/
def getNamed (cs : Array ConstantInfo) (n : Name) : IO ConstantInfo := do
  let some c := cs.find? (fun v=>v.name==n) | throw (IO.userError s!"missing {n}")
  return c
def emitDef (a b : ConstantInfo) : IO Unit := do
  let .defnInfo x := a | throw (IO.userError "expected original definition")
  let .defnInfo y := b | throw (IO.userError "expected alternate original definition")
  IO.println s!"DEF {x.name} LEVELS {(x.levelParams==y.levelParams)} TYPE {(x.type==y.type)} VALUE {(x.value==y.value)}"
  unless x.levelParams==y.levelParams && x.type==y.type && x.value==y.value do
    throw (IO.userError "original raw definition mismatch")
  IO.println s!"TYPE {x.type}"
  IO.println s!"VALUE {x.value}"
def emitThm (cs : Array ConstantInfo) (n : Name) : IO Unit := do
  let c ← getNamed cs n
  let .thmInfo t := c | throw (IO.userError s!"expected original theorem {n}")
  IO.println s!"THEOREM {n} LEVELS {t.levelParams}"
  IO.println s!"TYPE {t.type}"
  for d in c.getUsedConstantsAsSet do IO.println s!"ROOT_DEP {n} {d}"
def main (args : List String) : IO Unit := do
  let [actual,altBank,altAlias,first,tests] := args | throw (IO.userError "five pinned providers")
  let (m,r) ← readModuleData ⟨actual⟩
  let (b,rb) ← readModuleData ⟨altBank⟩
  let (p,rp) ← readModuleData ⟨altAlias⟩
  let (f,rf) ← readModuleData ⟨first⟩
  let (t,rt) ← readModuleData ⟨tests⟩
  let _keep := [r,rb,rp,rf,rt]
  emitDef (← getNamed m.constants `RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753)
    (← getNamed b.constants `RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753)
  emitDef (← getNamed m.constants `RectangularH3.PaperPencil.high_real_alias_poly2227)
    (← getNamed p.constants `RectangularH3.PaperPencil.high_real_alias_poly2227)
  emitThm m.constants `RectangularH3.Bank29.real89
  emitThm m.constants `RectangularH3.Bank29.offer91
  emitThm f.constants `RectangularH3.Bank29.use101
  emitThm t.constants `RectangularH3.Upper.Move.use103
  IO.println "ALL SIX EXACT ORIGINAL ROOTS READ, NO KERNEL REPLAY"
