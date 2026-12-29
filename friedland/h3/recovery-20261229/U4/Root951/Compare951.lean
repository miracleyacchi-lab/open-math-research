import Lean.Environment
open Lean
def main (args:List String):IO Unit:=do
  let [manifest,output] := args | throw (IO.userError "file list and module needed")
  let mut db:Std.HashMap Name ConstantInfo:={}
  for file in (←IO.FS.lines manifest) do
    let (m,_)←readModuleData file
    for v in m.constants do db:=db.insert v.name v
  let (m,_)←readModuleData output
  let mut count:=0
  let mut bodies:=0
  for v in m.constants do
    unless v.name.isAnonymous do
      let some old:=db[v.name]? | throw (IO.userError s!"unexpected name {v.name}")
      unless old.type==v.type && old.levelParams==v.levelParams do throw (IO.userError s!"type mismatch {v.name}")
      match old,v with
      | .defnInfo r, .defnInfo s =>
        unless r.value==s.value do throw (IO.userError s!"definition changed {v.name}")
        bodies:=bodies+1
      | .thmInfo r, .thmInfo s =>
        unless r.value==s.value do throw (IO.userError s!"theorem changed {v.name}")
        bodies:=bodies+1
      | .opaqueInfo r, .opaqueInfo s =>
        unless r.value==s.value do throw (IO.userError s!"opaque changed {v.name}")
        bodies:=bodies+1
      | .ctorInfo _,.ctorInfo _ | .inductInfo _,.inductInfo _ | .recInfo _,.recInfo _ => pure ()
      | _,_ => throw (IO.userError s!"unsupported constant {v.name}")
      count:=count+1
  unless m.constNames.contains `RectangularH3.Unified269.residual do throw (IO.userError "residual absent")
  if m.constNames.contains `RectangularH3.Unified269.exactRoot then throw (IO.userError "unexpected old theorem")
  IO.println s!"OK {count} original types, {bodies} original definition, theorem or opaque bodies, no extra axioms."
