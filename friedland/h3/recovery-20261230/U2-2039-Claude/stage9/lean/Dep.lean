import ClaudeR1329
open Lean Elab Command
partial def reach (env : Environment) (bad : NameSet) (n : Name) (memo : IO.Ref (Std.HashMap Name Bool)) : IO Bool := do
  if let some v := (← memo.get)[n]? then return v
  memo.modify (·.insert n false)   -- cycle guard
  let mut r := bad.contains n
  if !r then
    if let some ci := env.find? n then
      for x in ci.getUsedConstantsAsSet do
        if ← reach env bad x memo then r := true; break
  memo.modify (·.insert n r)
  return r
run_cmd do
  let env ← getEnv
  let bad : NameSet := [`RectangularH3.V24Central.incoming, `RectangularH3.V24Central.sendTo,
    `RectangularH3.V24Central.Piece.main, `RectangularH3.V24Central.Piece.tail, `RectangularH3.V24Central.Piece.which].foldl (·.insert ·) {}
  let memo ← IO.mkRef ({} : Std.HashMap Name Bool)
  let top ← reach env bad `RectangularH3.ClaudeU2.r1329 memo
  let mut hits : Array Name := #[]
  for l in (← IO.FS.lines "/home/claude/u2work/auto/transferredH.txt") do
    if l == "" then continue
    if ← reach env bad l.toName memo then hits := hits.push l.toName
  -- also: does anything in the scope chain (after1328) reach them?
  let chain ← reach env bad `RectangularH3.ClaudeU2.after1328 memo
  let tgt ← reach env bad `RectangularH3.Reduction980.secondPort1113 memo
  logInfo s!"r1329 reaches: {top}; after1328 reaches: {chain}; secondPort1113 reaches: {tgt}; items {hits.size}: {hits.toList}"
