import Lean.Environment
open Lean

/-! SOURCE-ONLY raw terminal identity compare. One accepted DP stage per
    invocation, only exact reached original providers. No project import or replay. -/
abbrev DB := Std.HashMap Name (ConstantInfo × String)

def lines (p : String) : IO (List String) := do
  return ((← IO.FS.readFile p).splitOn "\n").filter (· != "")

def kind : ConstantInfo → String
| .axiomInfo _ => "axiom"
| .defnInfo _ => "def"
| .thmInfo _ => "theorem"
| .opaqueInfo _ => "opaque"
| .quotInfo _ => "quot"
| .inductInfo _ => "inductive"
| .ctorInfo _ => "ctor"
| .recInfo _ => "recursor"

/-- Compare literal raw AST and level parameters, INCLUDING theorem values.
    Proof irrelevance is not silently used to excuse a mismatch in this audit. -/
def literalSame (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type &&
  (match a,b with
  | .defnInfo x,.defnInfo y => x.value == y.value
  | .thmInfo x,.thmInfo y => x.value == y.value
  | .opaqueInfo x,.opaqueInfo y => x.value == y.value
  | .axiomInfo _,.axiomInfo _ => true
  | .quotInfo _,.quotInfo _ => true
  | .inductInfo x,.inductInfo y => x.all == y.all && x.ctors == y.ctors && x.numParams == y.numParams && x.numIndices == y.numIndices
  | .ctorInfo x,.ctorInfo y => x.induct == y.induct && x.numParams == y.numParams && x.numFields == y.numFields
  | .recInfo x,.recInfo y => x.all == y.all
  | _,_ => false)

def mismatchTag (a b : ConstantInfo) : String :=
  if a.levelParams != b.levelParams then "LEVEL_MISMATCH"
  else if a.type != b.type then "TYPE_AST_MISMATCH"
  else if kind a != kind b then "KIND_MISMATCH"
  else if !literalSame a b then "VALUE_OR_FAMILY_MISMATCH"
  else "EXACT_LITERAL"

def main (args : List String) : IO Unit := do
  let [mapFile,actualFile] := args | throw (IO.userError "need reached-terminal map and exact accepted object")
  let rows ← lines mapFile
  let mut wanted : Std.HashMap Name String := {}
  let mut origPaths : Std.HashSet String := {}
  for row in rows do
    let [n,p] := row.splitOn "\t" | throw (IO.userError "bad terminal compare map")
    let name := n.toName
    if wanted.contains name then throw (IO.userError s!"duplicate terminal {n}")
    wanted := wanted.insert name p
    origPaths := origPaths.insert p
  let (m,r) ← readModuleData ⟨actualFile⟩
  let mut actual : DB := {}
  for ci in m.constants do if wanted.contains ci.name then actual := actual.insert ci.name (ci,actualFile)
  unless actual.size == wanted.size do throw (IO.userError s!"accepted raw names missing {actual.size}/{wanted.size}")
  let mut seen : NameSet := {}
  let mut mismatches := 0
  let _keep := r
  for p in origPaths.toList do
    let (source,rs) ← readModuleData ⟨p⟩
    let _keep2 := rs
    for ci in source.constants do
      if wanted[ci.name]? == some p then
        let some (old,_) := actual[ci.name]? | throw (IO.userError "accepted terminal absent")
        let tag := mismatchTag ci old
        if tag != "EXACT_LITERAL" then mismatches := mismatches + 1
        IO.println s!"COMPARE\t{ci.name}\t{tag}\t{kind ci}\t{p}\t{actualFile}"
        seen := seen.insert ci.name
  unless seen.size == wanted.size do throw (IO.userError s!"original raw names missing {seen.size}/{wanted.size}")
  IO.println s!"COMPARE_TOTAL\t{seen.size}\tmismatches={mismatches}"
