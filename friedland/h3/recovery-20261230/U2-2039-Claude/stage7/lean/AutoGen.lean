import Lean
open Lean Meta Elab Command

/-! Automatic absorption of existing GridSpan theorems.
For each theorem `∀ binders, GridSpan a b c (expected a b c)` whose
non-proof binders do not depend on proof binders, define
`D a b c := ∃ data, hyps` (the `Strict a b c` binder dropped) and prove
`Strict a b c → D a b c → GridSpan a b c (expected a b c)` by a kernel-checked term. -/

def gridName := `RectangularH3.GridSpan
def expName := `RectangularH3.expected
def strictName := `RectangularH3.Strict

def projs (hc : Expr) : Nat → MetaM (Array Expr)
  | 0 => pure #[]
  | 1 => pure #[hc]
  | n+2 => do
    let l ← mkAppM ``And.left #[hc]
    let r ← mkAppM ``And.right #[hc]
    let rest ← projs r (n+1)
    pure (#[l] ++ rest)

partial def elimChain (datas : Array Expr) (i : Nat) (h : Expr) (finish : Expr → MetaM Expr) : MetaM Expr := do
  if i == datas.size then finish h
  else
    let ty ← whnf (← inferType h)
    let some (_, p) := ty.app2? ``Exists | throwError "not exists"
    let x := datas[i]!
    let hty := (mkApp p x).headBeta
    withLocalDeclD `hh hty fun h' => do
      let res ← elimChain datas (i+1) h' finish
      let lam ← mkLambdaFVars #[x, h'] res
      mkAppM ``Exists.elim #[h, lam]

def absorb (nm : Name) (ci : ConstantInfo) (pn ln : Name) : MetaM Bool := do
  unless ci.levelParams.isEmpty do return false
  forallTelescopeReducing ci.type fun xs body => do
    let body ← instantiateMVars body
    unless body.isAppOfArity gridName 4 do return false
    let args := body.getAppArgs
    let (A,B,C,R) := (args[0]!, args[1]!, args[2]!, args[3]!)
    unless A.isFVar && B.isFVar && C.isFVar do return false
    unless R.isAppOfArity expName 3 && R.getAppArgs[0]! == A && R.getAppArgs[1]! == B && R.getAppArgs[2]! == C do return false
    let mut datas : Array Expr := #[]
    let mut hyps : Array Expr := #[]
    let mut stOpt : Option Expr := none
    for x in xs do
      let ld ← x.fvarId!.getDecl
      if ld.binderInfo.isInstImplicit then return false
      if x == A || x == B || x == C then continue
      let ty ← inferType x
      for y in hyps do
        if ty.containsFVar y.fvarId! then return false
      if ← isProp ty then
        if stOpt.isNone && ty.isAppOfArity strictName 3 && ty.getAppArgs[0]! == A && ty.getAppArgs[1]! == B && ty.getAppArgs[2]! == C then
          stOpt := some x
        else hyps := hyps.push x
      else datas := datas.push x
    let hypTys ← hyps.mapM inferType
    let conj := if hypTys.isEmpty then mkConst ``True else mkAndN hypTys.toList
    let mut e := conj
    for x in datas.reverse do
      e ← mkAppM ``Exists #[← mkLambdaFVars #[x] e]
    let predL ← instantiateMVars (← mkLambdaFVars #[A,B,C] e)
    if predL.hasFVar || predL.hasMVar then return false
    let rec fixBI : Nat → Expr → Expr
      | 0, e => e
      | n+1, .lam n' t b _ => .lam n' t (fixBI n b) .default
      | _, e => e
    let predL := fixBI 3 predL
    let pty ← inferType predL
    addDecl (Declaration.defnDecl { name := pn, levelParams := [], type := pty, value := predL, hints := .abbrev, safety := .safe })
    let goal := body
    let withSt (k : Expr → MetaM Expr) : MetaM Expr :=
      match stOpt with
      | some s => k s
      | none => withLocalDeclD `st (mkApp3 (mkConst strictName) A B C) k
    let v ← withSt fun st => do
      withLocalDeclD `h (mkApp3 (mkConst pn) A B C) fun h => do
        let h0 ← mkExpectedTypeHint h e
        let pf ← elimChain datas 0 h0 fun hc => do
          let ps ← projs hc hyps.size
          let argsE := xs.map fun x =>
            match hyps.findIdx? (· == x) with
            | some i => ps[i]!
            | none => x
          let pfb := mkAppN (mkConst nm) argsE
          let t ← inferType pfb
          unless ← isDefEq t goal do throwError "type"
          pure pfb
        mkLambdaFVars #[A,B,C,st,h] pf
    let v ← instantiateMVars v
    let ty ← inferType v
    if v.hasFVar || v.hasMVar || ty.hasFVar then return false
    -- make a b c explicit in the lemma type as well (lambdas over fvars of implicit decls)
    let v := fixBI 3 v
    let ty ← inferType v
    addDecl (Declaration.thmDecl { name := ln, levelParams := [], type := ty, value := v })
    return true

def genAuto (pfx : String) (skip : List String) (skipFile : String := "") : CommandElabM Unit := do
  let env ← getEnv
  let skipLines : Array String ← if skipFile == "" then pure #[] else IO.FS.lines skipFile
  let skipNames : NameSet := skipLines.foldl (fun (s : NameSet) l => s.insert ((l.splitOn " ")[0]!).toName) {}
  let mut items : Array (Name × Name × Name) := #[]
  let mut k := 0
  for (nm, ci) in env.constants.toList do
    if nm.isInternal then continue
    unless (nm.toString.startsWith "RectangularH3") do continue
    if skip.any (fun s => (nm.toString.splitOn s).length > 1) then continue
    if skipNames.contains nm then continue
    let .thmInfo _ := ci | continue
    unless ci.type.getUsedConstants.contains gridName do continue
    let pn := `RectangularH3.ClaudeAuto ++ Name.mkSimple s!"{pfx}D{k+1}"
    let ln := `RectangularH3.ClaudeAuto ++ Name.mkSimple s!"{pfx}G{k+1}"
    let ok ← liftTermElabM <| (do
        let s ← saveState
        try absorb nm ci pn ln
        catch _ =>
          s.restore
          pure false)
    if ok then
      k := k + 1
      items := items.push (nm, pn, ln)
  logInfo s!"{pfx}: {items.size} items"
  IO.FS.writeFile s!"{pfx}.items" ("\n".intercalate (items.toList.map fun (a,b,c) => s!"{a} {b} {c}"))
