import Lean.Environment
open Lean
/- Read exact type/definition for T: names, direct deps for D: names, one
verified provider read. Neither imports project nor checks proofs. -/
def main (args : List String) : IO Unit := do
 let file :: keys := args | throw (IO.userError "need exact provider and qualified T:/D: keys")
 let (md,reg) ← readModuleData ⟨file⟩
 let _keep := [reg]
 let mut found := 0
 for ci in md.constants do
  let n:=ci.name.toString
  if keys.contains ("T:"++n) then
   found:=found+1
   IO.println s!"NAME {n}\nTYPE {ci.type}"
   match ci with
   | .defnInfo d => IO.println s!"DEF {d.value}\n"
   | _ => IO.println "NON-DEF\n"
  if keys.contains ("D:"++n) then
   found:=found+1
   IO.println s!"ROOT\t{n}"
   for dep in ci.getUsedConstantsAsSet do
    IO.println s!"DEP\t{dep}"
 unless found == keys.length do throw (IO.userError s!"expected {keys.length}, found {found}")
 IO.println s!"MATCHES {found}"
