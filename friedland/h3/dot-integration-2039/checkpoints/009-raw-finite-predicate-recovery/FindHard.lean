import Lean.Environment
open Lean
public unsafe def main (args : List String) : IO Unit := do
 for file in args do
  let (md, reg) ← readModuleData ⟨file⟩
  let _keep := [reg]
  for ci in md.constants do
    let name := ci.name.toString
    if name.endsWith "CurrentP71.hard" || name.endsWith "literalFiniteWindow0031" || name.endsWith "mixedCollisionShortHit1225" then
      IO.println s!"FILE {file} NAME {name} TYPE {ci.type} BODY {ci.value? (allowOpaque:=true)}"
