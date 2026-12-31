import Lean
open Lean
partial def body : Expr → Expr
  | .forallE _ _ b _ => body b
  | e => e
def natLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => if e.isAppOfArity `OfNat.ofNat 3 then
           match e.getAppArgs[1]! with
           | .lit (.natVal n) => some n
           | _ => none
         else none
def show1 (e : Expr) : String := match natLit? e with
  | some n => toString n
  | none => if e.isBVar then "_" else "?"
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let rows ← IO.FS.lines args[0]!
  let mut want : Std.HashMap String String := {}
  for r in rows do
    let p := r.splitOn "\t"
    if p[1]!.startsWith "concl-not-generic" then want := want.insert p[0]! p[2]!
  let files := want.toList.map (·.2) |>.eraseDups
  let mut out : Array String := #[]
  for f in files do
    let f : System.FilePath := f
    let (m, _) ← readModuleData f
    for ci in m.constants do
      let nm := ci.name.toString
      if want.get? nm == some f.toString then
        let b := body ci.type
        let a := b.getAppArgs
        out := out.push s!"{nm}\t{show1 a[0]!}\t{show1 a[1]!}\t{show1 a[2]!}"
  IO.FS.writeFile args[1]! ("\n".intercalate out.toList)
  IO.println s!"rows {out.size}"
