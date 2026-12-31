import Lean
open Lean

partial def concl : Expr → Expr
  | .forallE _ _ b _ => concl b
  | e => e

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let files ← IO.FS.lines args[0]!
  let mut out : Array String := #[]
  let mut nf := 0
  for f in files do
    if f == "" then continue
    nf := nf + 1
    try
      let (m, region) ← readModuleData f
      for ci in m.constants do
        let .thmInfo _ := ci | continue
        let c := concl ci.type
        if c.isAppOf `RectangularH3.GridSpan then
          let args := c.getAppArgs
          let ok := args.size == 4 && args[3]!.isAppOf `RectangularH3.expected
          out := out.push s!"{ci.name}\t{ok}\t{f}\t{ci.type.approxDepth}"
      region.free
    catch e => IO.eprintln s!"ERR {f} {e}"
  IO.FS.writeFile args[1]! ("\n".intercalate out.toList)
  IO.println s!"files {nf} thms {out.size}"
