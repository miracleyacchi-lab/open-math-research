import ClaudeR1328
open Lean Elab Command Meta
set_option pp.proofs false
set_option pp.fullNames true
def coreStop : List Name := [`RectangularH3.deficit, `RectangularH3.L, `RectangularH3.expected, `RectangularH3.Upper,
  `RectangularH3.Strict, `RectangularH3.GridSpan, `RectangularH3.Backwards107.Scope]
run_cmd do
  let env ← getEnv
  let mut todo : Array Name := #[`RectangularH3.ClaudeU2.after1328, `RectangularH3.U2Sector40.trim1112,
    `RectangularH3.Reduction980.tail1098, `RectangularH3.U2Sector40.bounds1086, `RectangularH3.U2Sector40.region1086,
    `RectangularH3.U2Sector40.further1094, `RectangularH3.Backwards107.YearEnd.RootPortSecond198,
    `RectangularH3.Backwards107.CurrentP71.hard]
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || coreStop.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let .defnInfo d := ci | continue
    unless n.toString.startsWith "RectangularH3" do continue
    let s ← liftTermElabM <| do
      let t ← ppExpr d.type
      let v ← ppExpr d.value
      pure s!"def {n} : {t} :=\n{v}\n"
    out := out.push s
    for x in d.value.getUsedConstants do
      unless seen.contains x do todo := todo.push x
  IO.FS.writeFile "chain_defs.txt" ("\n".intercalate out.toList)
  logInfo s!"defs {out.size}"
