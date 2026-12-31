import Lean.Environment
open Lean
/-- Raw declaration dependency census only. No importModules, no kernel replay,
no definition or predicate recreation. Exact type/value dependency names. -/
abbrev DB := Std.HashMap Name (ConstantInfo × String)

def valSame (l r : ConstantInfo) : Bool :=
  l.type == r.type && l.levelParams == r.levelParams &&
  (match l,r with
  | .defnInfo a,.defnInfo b => a.value == b.value
  | .thmInfo _,.thmInfo _ => true -- chosen provider theorem has same actual type
  | .opaqueInfo a,.opaqueInfo b => a.value == b.value
  | .inductInfo a,.inductInfo b => a.all == b.all && a.ctors == b.ctors
  | .ctorInfo a,.ctorInfo b => a.induct == b.induct
  | .recInfo a,.recInfo b => a.all == b.all
  | .axiomInfo _,.axiomInfo _ => true
  | _,_ => false)
partial def visit (base db : DB) (conflicts : NameSet) (n : Name) (seen : NameSet) : IO NameSet := do
  if seen.contains n then return seen
  let mut s := seen.insert n
  if [`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat,`Lean.trustCompiler].contains n then
    throw (IO.userError s!"BANNED dependency {n}")
  if let some (old,p) := base[n]? then
    if let some (ci,_) := db[n]? then
      unless valSame ci old do throw (IO.userError s!"accepted F base raw identity mismatch {n}")
    IO.println s!"ACCEPTED_BASE\t{n}\t{p}"
    return s
  let some (ci,p) := db[n]? | do IO.println s!"MISSING\t{n}"; return s
  if conflicts.contains n then throw (IO.userError s!"conflicting reached raw definition {n}")
  if ci.isUnsafe then throw (IO.userError s!"unsafe reached declaration {n}")
  IO.println s!"SELECTED\t{n}\t{p}"
  let mut deps := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo v =>
    for j in v.all do
      deps := deps.insert j
      if let some (.inductInfo t,_) := db[j]? then
        for k in t.ctors do deps := deps.insert k
  | .ctorInfo v => deps := deps.insert v.induct
  | .recInfo v => for j in v.all do deps := deps.insert j
  | _ => pure ()
  for x in deps do
    if x != n then s ← visit base db conflicts x s
  return s

def lines (p : String) : IO (List String) := do
  return ((← IO.FS.readFile p).splitOn "\n").filter (· != "")

def main (args : List String) : IO Unit := do
  let [rootsFile,filesFile,baseFile] := args | throw (IO.userError "need roots file, exact provider paths file, accepted base paths file")
  let roots ← lines rootsFile
  let paths ← lines filesFile
  let basePaths ← lines baseFile
  let mut base : DB := {}
  let mut db : DB := {}
  let mut conflicts : NameSet := {}
  let mut regions := []
  for p in basePaths do
    let (m,r) ← readModuleData ⟨p⟩
    regions := r::regions
    for ci in m.constants do base := base.insert ci.name (ci,p)
  for p in paths do
    let (m,r) ← readModuleData ⟨p⟩
    regions := r::regions
    for ci in m.constants do
      if let some (old,_) := db[ci.name]? then
        unless valSame ci old do conflicts := conflicts.insert ci.name
      else db := db.insert ci.name (ci,p)
  let _keep := regions
  IO.println s!"DB\t{db.size}\tproviders={paths.length}\tconflicts={conflicts.size}"
  for fragment in ["grid_of_complex","SpanAt","GridSpan","direct_rank_top_window0711","literalFiniteWindow0031","fastGrid","firstPlan","everyOutput","allPlanV"] do
    for (n,(_,p)) in db.toList do
      if n.toString.endsWith ("."++fragment) then IO.println s!"DISCOVER\t{n}\t{p}"
  let mut s : NameSet := {}
  for r in roots do
    IO.println s!"ROOT\t{r}"
    s ← visit base db conflicts r.toName s
  IO.println s!"TOTAL VISITED\t{s.size}"
