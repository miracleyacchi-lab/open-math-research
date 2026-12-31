import Lean
open Lean

partial def tele : Expr → Array (Name × Expr × BinderInfo) → Array (Name × Expr × BinderInfo) × Expr
  | .forallE n t b bi, acc => tele b (acc.push (n, t, bi))
  | e, acc => (acc, e)

def propHeads : List Name := [`LE.le, `LT.lt, `Eq, `Ne, `And, `Or, `Not, `Exists, `Iff, `GE.ge, `GT.gt, `Dvd.dvd, `True, `False,
  `RectangularH3.Strict, `Nat.Prime, `Membership.mem]

def looksProp (t : Expr) : Bool :=
  match t with
  | .forallE _ _ _ _ => true   -- implications / ∀ statements
  | _ => let h := t.getAppFn; match h with
     | .const n _ => propHeads.contains n || (n.toString.startsWith "RectangularH3" && t.getAppNumArgs ≥ 3 && !(n.toString.endsWith "Scope"))
     | _ => false

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let wanted := (← IO.FS.lines args[0]!).foldl (fun s l => s.insert l.toName) ({} : NameSet)
  let files ← IO.FS.lines args[1]!
  let mut out : Array String := #[]
  let mut seen : NameSet := {}
  for f in files do
    if f == "" then continue
    let (m, region) ← readModuleData f
    for ci in m.constants do
      let .thmInfo _ := ci | continue
      unless wanted.contains ci.name do continue
      if seen.contains ci.name then continue
      seen := seen.insert ci.name
      let (bs, body) := tele ci.type #[]
      let n := bs.size
      let args := body.getAppArgs
      let isB (e : Expr) := e.isBVar
      let mut reasons : Array String := #[]
      unless args.size == 4 && isB args[0]! && isB args[1]! && isB args[2]! do reasons := reasons.push "concl-not-generic"
      if !ci.levelParams.isEmpty then reasons := reasons.push "universe"
      let mut proofIdx : Array Nat := #[]
      for i in [0:n] do
        let (_, t, bi) := bs[i]!
        if bi.isInstImplicit then reasons := reasons.push "inst"
        -- dependency on earlier proof binders (de Bruijn: loose bvar j refers to binder i-1-j)
        let depOnProof := proofIdx.any (fun p => t.hasLooseBVar (i - 1 - p))
        if depOnProof then reasons := reasons.push "dep-on-proof"
        if looksProp t then proofIdx := proofIdx.push i
        else if t.isSort || (t.getAppFn.isConstOf `RectangularH3.Backwards107.Scope) || (match t with | .forallE .. => true | _ => false) then
          reasons := reasons.push "higher-order"
      out := out.push s!"{ci.name}\t{",".intercalate (reasons.toList.eraseDups)}\t{f}"
    let _ := region
  IO.FS.writeFile args[2]! ("\n".intercalate out.toList)
  IO.println s!"rows {out.size}"
