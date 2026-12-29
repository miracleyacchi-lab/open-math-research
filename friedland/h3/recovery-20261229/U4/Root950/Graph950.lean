import Lean.Environment
open Lean
def main (args:List String):IO Unit:=do
  initSearchPath (← findSysroot)
  let root:=(args.headD "Pin950").toName
  let env ← importModules #[{module:=root}] {} 0 (leakEnv:=true) (loadExts:=false)
  for nm in env.header.moduleNames do
    let f ← findOLean nm
    IO.println s!"M\t{nm}\t{f}"
  let obj:=(args[1]?).getD "../base/lane/k61/replay/objects/IndependentLeafPortsForActual199Dec25.olean"
  let (m,_) ← readModuleData obj
  let key:=`RectangularH3.Backwards107.YearEnd.RootPortFourth198
  let some (.defnInfo a):=m.constants.find? (fun ci=>ci.name==key) | throw (IO.userError "no original")
  let some (.defnInfo b):=env.find? key | throw (IO.userError "no target")
  unless a.type==b.type && a.value==b.value do throw (IO.userError "different expression")
  IO.println s!"OK\t{key}\tidentical kernel terms"
