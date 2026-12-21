import Lean.Util.FoldConsts
import Lean.Environment
import Lean.Util.Paths

open Lean

def owner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.allImportedModuleNames[i]!
  | none => .anonymous

def watched (n : Name) : Bool :=
  let s := toString n
  ["valid_case3a_high_split_minimum_0925", "case3a_local_grid_minimum_0925",
   "case3a_local_grid_abstract_0848", "case3a_complex_alg_closed_minimum_0925",
   "actual_case3a_grid", "actual_case3a_schubert_from_fixedP_maximum",
   "actual_case3a_grid_from_native_point", "fixedP_simultaneous_simple_spectrum",
   "fixedP_simple_shift_eigenbasis", "polynomial_image_proper_of_card_lt",
   "finite_polynomial_images_proper"].any (fun tail => s.endsWith tail)

/-- Read stock compiled declarations for a dependency report, not a proof
or a replacement for strict Lean or the independent kernel. -/
def main (args : List String) : IO Unit := do
  let mod :: decls := args | throw (IO.userError "module declaration...")
  if decls.isEmpty then throw (IO.userError "missing declaration roots")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {} (loadExts := false)
  let mut work := decls.toArray.map String.toName
  let mut seen : NameHashSet := {}
  let mut counts : Std.HashMap Name Nat := {}
  let mut ix := 0
  while ix < work.size do
    let n := work[ix]!
    ix := ix+1
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw (IO.userError s!"missing {n}")
    let m := owner env n
    counts := counts.insert m ((counts.getD m 0)+1)
    if watched n then
      IO.println s!"DECL\t{m}\t{n}"
    for dep in c.getUsedConstantsAsSet do
      if !(seen.contains dep) then work := work.push dep
      if watched n then IO.println s!"EDGE\t{n}\t{owner env dep}\t{dep}"
  for (m,k) in counts.toArray do IO.println s!"MODULE\t{m}\t{k}"
  IO.println s!"TOTAL\t{seen.size}\t{counts.size}\t{env.allImportedModuleNames.size}"
