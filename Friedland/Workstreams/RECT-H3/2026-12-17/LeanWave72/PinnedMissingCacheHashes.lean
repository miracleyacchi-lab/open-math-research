import Cache.Requests
open Lean Cache Cache.Hashing Cache.IO System
def main : IO Unit := CacheM.run do
  let memo ← getHashMemo ∅
  let h ← memo.filterByRootModules [`Mathlib.Analysis.Complex.Polynomial.Basic]
  let files := h.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  for (m, n) in files do
    let path := FilePath.mk (".lake/build/lib/lean/" ++ m.toString.replace "." "/" ++ ".olean")
    if m.toString.startsWith "Mathlib." && !(← path.pathExists) then
      IO.println s!"{m} {n.asLTar}"
