import MultiRoot1112
import Large1086
import Front1094
open Lean Meta Elab Command
open RectangularH3

partial def collect (env : Environment) (stop : NameSet) (n : Name) (acc : Array Name) (seen : NameSet) : Array Name × NameSet :=
  if seen.contains n || stop.contains n then (acc, seen) else
  let seen := seen.insert n
  match env.find? n with
  | some (.defnInfo v) =>
    if !(`RectangularH3).isPrefixOf n then (acc, seen) else
    let consts := v.value.getUsedConstants
    let (acc, seen) := consts.foldl (fun (a, s) c => collect env stop c a s) (acc, seen)
    (acc.push n, seen)
  | _ => (acc, seen)

elab "#unfoldAll" : command => do
  let env ← getEnv
  let stop : NameSet := [``RectangularH3.GridSpan, ``RectangularH3.Strict, ``RectangularH3.expected,
     ``RectangularH3.deficit, ``RectangularH3.L].foldl (·.insert ·) {}
  let roots := [``RectangularH3.U2Sector40.trim1112, ``RectangularH3.U2Sector40.bounds1086, ``RectangularH3.U2Sector40.region1086, ``RectangularH3.U2Sector40.further1094]
  let mut acc := #[]; let mut seen : NameSet := {}
  for r in roots do
    (acc, seen) := collect env stop r acc seen
  logInfo m!"count {acc.size}"
  for n in acc do
    let some (.defnInfo v) := env.find? n | continue
    let fmt ← liftTermElabM <| ppExpr v.value
    logInfo m!"### {n} : {← liftTermElabM <| ppExpr v.type}\n{fmt}"
#unfoldAll
