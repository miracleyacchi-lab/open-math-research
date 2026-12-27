module
import Lean.Replay
import Lean.Util.FoldConsts
open Lean
namespace H3Subset
def stop {α:Type} (s:String) : IO α := throw <| IO.userError s
def same (a b:ConstantInfo):Bool := Id.run do
  if a.type != b.type || a.levelParams != b.levelParams then return false
  match a,b with
  | .defnInfo x,.defnInfo y => return x.value==y.value && x.safety==y.safety
  | .thmInfo _,.thmInfo _ => return true
  | .opaqueInfo x,.opaqueInfo y => return x.value==y.value && x.isUnsafe==y.isUnsafe
  | .inductInfo x,.inductInfo y => return x.numParams==y.numParams && x.numIndices==y.numIndices && x.all==y.all && x.ctors==y.ctors && x.numNested==y.numNested && x.isRec==y.isRec && x.isUnsafe==y.isUnsafe && x.isReflexive==y.isReflexive
  | .ctorInfo x,.ctorInfo y => return x==y
  | .recInfo x,.recInfo y => return x==y
  | .axiomInfo x,.axiomInfo y => return x.isUnsafe==y.isUnsafe
  | _,_ => return false
def lines (s:String):List String := (s.splitOn "\n").filter (!·.isEmpty)
end H3Subset
open H3Subset
public unsafe def main (args:List String):IO Unit := do
  let [mode,parents,providers,roots,out,file] :=args | stop "mode parents providers requested targetModule path"
  initSearchPath (←findSysroot)
  let some rp ← IO.getEnv "H3_VERIFIED_REAL_PROVIDERS" | stop "missing real provider list"
  Lean.searchPathRef.set ((rp.splitOn ":").map System.FilePath.mk)
  let imports:Array Import:=((lines (←IO.FS.readFile parents)).map (fun n=>({module:=n.toName}:Import))).toArray
  IO.eprintln s!"READING CANONICAL PARENTS {imports.size}"
  let orig←importModules imports {} 0 (loadExts:=false)
  IO.eprintln "READ PARENTS"
  let mut donor:Std.HashMap Name (String×ConstantInfo):={}
  let mut keep: Array CompactedRegion :=#[]
  for r in lines (←IO.FS.readFile providers) do
    let [m,path]:=r.splitOn "\t" | stop "bad provider row"
    IO.eprintln s!"DONOR {m}"
    let (md,reg)←readModuleData ⟨path⟩
    keep:=keep.push reg
    for c in md.constants do
      if let some (other,old):=donor[c.name]? then
        unless same old c do stop s!"different input from {other} and {m} for {c.name}"
      else donor:=donor.insert c.name (m,c)
  let mut todo:List Name:=(lines (←IO.FS.readFile roots)).map String.toName
  let mut seen:NameSet:={}
  let mut add:Std.HashMap Name ConstantInfo:={}
  let mut plan:Array String:=#[]
  let mut missing:Array String:=#[]
  IO.eprintln s!"READ RAW {donor.size} CONSTANTS"
  while !todo.isEmpty do
    let n:=todo.head!;todo:=todo.tail!
    if seen.contains n then continue
    seen:=seen.insert n
    if let some ci:=orig.find? n then
      if let some (_,o):=donor[n]? then
        unless same ci o do stop s!"original definition/type mismatch at {n}"
      continue
    let some (m,ci):=donor[n]? |
      if mode == "scan" then
        missing := missing.push n.toString
        continue
      else stop s!"missing mathematical constant {n}"
    if ci.isUnsafe || ci.isPartial then stop s!"unsafe/partial new declaration {n}"
    match ci with
    | .axiomInfo _ | .quotInfo _ => stop s!"cannot introduce axiom/quotient {n}"
    | .inductInfo i => todo:=i.all++i.ctors++todo
    | .ctorInfo c => todo:=c.induct::todo
    | .recInfo r => todo:=r.all++todo
    | _ => pure ()
    add:=add.insert n ci;plan:=plan.push (m++"\t"++n.toString)
    todo:=ci.getUsedConstantsAsSet.toList++todo
  if mode=="scan" then
    IO.FS.writeFile file (String.intercalate "\n" plan.toList++"\n")
    IO.FS.writeFile (file++".missing") (String.intercalate "\n" missing.toList++"\n")
    IO.println s!"MISSING TOTAL {missing.size}"
  else if mode=="check" then
    let fresh←Lean.Environment.replay add (orig.setMainModule out.toName)
    let mut cs:Array ConstantInfo:=#[]
    for (n,ci) in add.toList do
      let some got:=fresh.toKernelEnv.find? n | stop s!"not checked: {n}"
      unless same got ci do stop s!"changed after replay {n}"
      if got.value? (allowOpaque:=true) != ci.value? (allowOpaque:=true) then stop s!"proof/body changed {n}"
      cs:=cs.push got
    let md:ModuleData:={isModule:=false,imports:=imports,constNames:=cs.map (·.name),constants:=cs,extraConstNames:=#[],entries:=#[]}
    saveModuleData ⟨file⟩ out.toName md
    IO.println s!"STOCK_KERNEL_REPLAY_DO_CHECK_TRUE {cs.size}"
  else stop "mode must be scan or check"
  IO.println s!"ORIGINAL_REQUIRED {seen.toList.length} ADDED {add.size} REGIONS {keep.size}"
