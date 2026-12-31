import AutoGen
open Lean Meta Elab Command

/-- Variant for conclusions `GridSpan ea eb ec (expected ea eb ec)` whose
arguments are arbitrary terms in the data binders (e.g. a literal first side):
`D a b c := ∃ data, a = ea ∧ b = eb ∧ c = ec ∧ hyps`. -/
def absorbGen (nm : Name) (ci : ConstantInfo) (pn ln : Name) : MetaM Bool := do
  unless ci.levelParams.isEmpty do return false
  forallTelescopeReducing ci.type fun xs body => do
    let body ← instantiateMVars body
    unless body.isAppOfArity gridName 4 do return false
    let args := body.getAppArgs
    let (ea,eb,ec,R) := (args[0]!, args[1]!, args[2]!, args[3]!)
    unless R.isAppOfArity expName 3 && R.getAppArgs[0]! == ea && R.getAppArgs[1]! == eb && R.getAppArgs[2]! == ec do return false
    if ea.isFVar && eb.isFVar && ec.isFVar then return false   -- handled by absorb
    let mut datas : Array Expr := #[]
    let mut hyps : Array Expr := #[]
    for x in xs do
      let ld ← x.fvarId!.getDecl
      if ld.binderInfo.isInstImplicit then return false
      let ty ← inferType x
      for y in hyps do
        if ty.containsFVar y.fvarId! then return false
      if ← isProp ty then hyps := hyps.push x
      else datas := datas.push x
    for y in hyps do
      if ea.containsFVar y.fvarId! || eb.containsFVar y.fvarId! || ec.containsFVar y.fvarId! then return false
    let nat := mkConst ``Nat
    withLocalDeclD `a nat fun A => withLocalDeclD `b nat fun B => withLocalDeclD `c nat fun C => do
      let eqs := #[← mkEq A ea, ← mkEq B eb, ← mkEq C ec]
      let hypTys ← hyps.mapM inferType
      let conj := mkAndN (eqs ++ hypTys).toList
      let mut e := conj
      for x in datas.reverse do
        e ← mkAppM ``Exists #[← mkLambdaFVars #[x] e]
      let predL ← instantiateMVars (← mkLambdaFVars #[A,B,C] e)
      if predL.hasFVar || predL.hasMVar then return false
      let pty ← inferType predL
      addDecl (Declaration.defnDecl { name := pn, levelParams := [], type := pty, value := predL, hints := .abbrev, safety := .safe })
      let goal := mkApp4 (mkConst gridName) A B C (mkApp3 (mkConst expName) A B C)
      let v ← withLocalDeclD `st (mkApp3 (mkConst strictName) A B C) fun st => do
        withLocalDeclD `h (mkApp3 (mkConst pn) A B C) fun h => do
          let h0 ← mkExpectedTypeHint h e
          let pf ← elimChain datas 0 h0 fun hc => do
            let ps ← projs hc (3 + hyps.size)
            let argsE := xs.map fun x =>
              match hyps.findIdx? (· == x) with
              | some i => ps[3+i]!
              | none => x
            let pfb := mkAppN (mkConst nm) argsE
            -- transport along a = ea, b = eb, c = ec
            let ha ← mkEqSymm ps[0]!
            let hb ← mkEqSymm ps[1]!
            let hcq ← mkEqSymm ps[2]!
            let G (x y z : Expr) := mkApp4 (mkConst gridName) x y z (mkApp3 (mkConst expName) x y z)
            let m1 ← withLocalDeclD `x nat fun x => mkLambdaFVars #[x] (G x eb ec)
            let p1 ← mkEqNDRec m1 pfb ha
            let m2 ← withLocalDeclD `y nat fun y => mkLambdaFVars #[y] (G A y ec)
            let p2 ← mkEqNDRec m2 p1 hb
            let m3 ← withLocalDeclD `z nat fun z => mkLambdaFVars #[z] (G A B z)
            let p3 ← mkEqNDRec m3 p2 hcq
            unless ← isDefEq (← inferType p3) goal do throwError "type"
            pure p3
          mkLambdaFVars #[A,B,C,st,h] pf
      let v ← instantiateMVars v
      if v.hasFVar || v.hasMVar then return false
      let ty ← inferType v
      addDecl (Declaration.thmDecl { name := ln, levelParams := [], type := ty, value := v })
      return true

def genAutoGen (pfx : String) (skip : List String) : CommandElabM Unit := do
  let env ← getEnv
  let mut items : Array (Name × Name × Name) := #[]
  let mut k := 0
  for (nm, ci) in env.constants.toList do
    if nm.isInternal then continue
    unless (nm.toString.startsWith "RectangularH3") do continue
    if skip.any (fun s => (nm.toString.splitOn s).length > 1) then continue
    let .thmInfo _ := ci | continue
    unless ci.type.getUsedConstants.contains gridName do continue
    let pn := `RectangularH3.ClaudeAuto ++ Name.mkSimple s!"{pfx}D{k+1}"
    let ln := `RectangularH3.ClaudeAuto ++ Name.mkSimple s!"{pfx}G{k+1}"
    let ok ← liftTermElabM <| (do
        let s ← saveState
        try absorbGen nm ci pn ln
        catch _ =>
          s.restore
          pure false)
    if ok then
      k := k + 1
      items := items.push (nm, pn, ln)
  logInfo s!"{pfx}: {items.size} items"
  IO.FS.writeFile s!"{pfx}.items" ("\n".intercalate (items.toList.map fun (a,b,c) => s!"{a} {b} {c}"))
