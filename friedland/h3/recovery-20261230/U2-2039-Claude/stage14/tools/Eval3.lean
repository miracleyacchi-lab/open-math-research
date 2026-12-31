import ClaudeLarge811
open Lean Meta Elab Command
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980 RectangularH3.ClaudeU2

def RowP (a b c : ℕ) : Prop :=
  Strict a b c ∧ ScopeRankTopGuard0711 (after1333 S) a b c ∧
    deficit a b c ≤ 3 * b ∧ L a b + 5 ≤ c ∧
    ¬band91Hit0013 a b c ∧ ¬fiveGap5SevenHit1338 a b c ∧ ¬halfRemainderHit1520 a b c ∧
    ¬evenTwoRowSlackHit1520 a b c ∧ ¬oddTwoRowSlackHit1550 a b c ∧ ¬unitRemainderHit1550 a b c ∧
    ¬partialRemainderHit2101 a b c ∧ ¬freePeriodRemainderHit2135 a b c ∧ ¬twoSlotPeriodHit2135 a b c ∧
    ¬hybridRowPeriodHit2135 a b c ∧ ¬arbitraryColourPlanHit2135 a b c ∧
    ¬effectiveFloorRawPeriodHit560185 a b c ∧ CurrentP71.hard a b c (expected a b c)

namespace Probe
inductive TV | t | f | u deriving Repr, BEq, Inhabited

def relHeads : List Name := [``LE.le, ``LT.lt, ``Eq, ``Ne, ``GE.ge, ``GT.gt, ``Dvd.dvd, ``True, ``False]

def tryDecide0 (e : Expr) : MetaM TV := do
  if e.hasFVar then return .u
  let inst? ← (synthInstance? (mkApp (mkConst ``Decidable) e) : MetaM (Option Expr))
  match inst? with
  | none => return .u
  | some inst =>
    let t := mkApp2 (mkConst ``Decidable.decide) e inst
    let b ← unsafe evalExpr Bool (mkConst ``Bool) t
    return if b then .t else .f

partial def boundEx (B : Nat) (e : Expr) : Expr :=
  match e with
  | .app f x =>
    match e.getAppFnArgs with
    | (``Exists, #[ty, .lam n bt body bi]) =>
      if ty.isConstOf ``Nat then
        let lt := mkApp4 (mkConst ``LT.lt [levelZero]) (mkConst ``Nat) (mkConst ``instLTNat) (.bvar 0) (mkNatLit B)
        let body' := boundEx B body
        mkApp2 (mkConst ``Exists [levelOne]) ty (.lam n bt (mkApp2 (mkConst ``And) lt body') bi)
      else .app (boundEx B f) (boundEx B x)
    | _ => .app (boundEx B f) (boundEx B x)
  | .lam n t b bi => .lam n (boundEx B t) (boundEx B b) bi
  | .forallE n t b bi => .forallE n (boundEx B t) (boundEx B b) bi
  | .letE n t v b nd => .letE n t (boundEx B v) (boundEx B b) nd
  | .mdata m b => .mdata m (boundEx B b)
  | _ => e

partial def exDepth : Expr → Nat
  | e@(.app f x) =>
    match e.getAppFnArgs with
    | (``Exists, #[_, .lam _ _ body _]) => 1 + exDepth body
    | _ => max (exDepth f) (exDepth x)
  | .lam _ _ b _ => exDepth b
  | .forallE _ _ b _ => exDepth b
  | .letE _ _ v b _ => max (exDepth v) (exDepth b)
  | .mdata _ b => exDepth b
  | _ => 0

def natBinder (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``Exists, #[_, _]) => false
  | _ => if e.isForall then false else true

def tryBounded (e : Expr) (B : Nat) : MetaM TV := do
  let e' := boundEx B e
  let r ← tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 30000000}) (tryDecide0 e'))
    (fun _ => return .u)
  -- a true bounded existential means the original holds; false says nothing
  return if r == .t then .t else .u

def tryDecide (e : Expr) : MetaM TV := do
  if e.isAppOf ``Exists then
    let k := exDepth e
    let h ← IO.FS.Handle.mk "/home/claude/u2work/eval2/trace.txt" .append
    h.putStrLn s!"[ex depth {k}]"
    h.flush
    let bounds := if k ≤ 1 then [64, 1200] else if k == 2 then [30, 150] else [16]
    for B in bounds do
      let r ← try tryBounded e B catch _ => pure .u
      if r == .t then return .t
    return .u
  if !natBinder e then return .u
  let h ← IO.FS.Handle.mk "/home/claude/u2work/eval2/trace.txt" .append
  if e.approxDepth < 25 then
    let fmt ← ppExpr e
    h.putStrLn s!"[atom] {String.ofList ((toString fmt).toList.take 3000)}"
  else h.putStrLn s!"[atom] {e.getAppFn.constName?} depth={e.approxDepth}"
  h.flush
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 30000000}) (tryDecide0 e))
    (fun _ => do IO.eprintln "[timeout]"; return .u)


def evalNatClosed (e : Expr) : MetaM (Option Nat) := do
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then return none
  try
    let v ← unsafe evalExpr Nat (mkConst ``Nat) e
    return some v
  catch _ => return none

def isB (k : Nat) (e : Expr) : Bool := match e with | .bvar i => i == k | _ => false

/-- Try to solve an equation for bvar k. -/
def solveEq (k : Nat) (l r : Expr) : MetaM (Option Nat) := do
  let tryOne (x c : Expr) : MetaM (Option Nat) := do
    if isB k x then return ← evalNatClosed c
    match x.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, p, q]) =>
      if isB k q then
        match (← evalNatClosed c), (← evalNatClosed p) with
        | some cv, some pv => return (if pv ≤ cv then some (cv - pv) else none)
        | _, _ => return none
      if isB k p then
        match (← evalNatClosed c), (← evalNatClosed q) with
        | some cv, some qv => return (if qv ≤ cv then some (cv - qv) else none)
        | _, _ => return none
      return none
    | _ => return none
  if let some v ← tryOne l r then return some v
  tryOne r l

partial def findSolve (k : Nat) (e : Expr) : MetaM (Option Nat) := do
  match e.getAppFnArgs with
  | (``And, #[p, q]) =>
    if let some v ← findSolve k p then return some v
    findSolve k q
  | (``Eq, #[ty, l, r]) =>
    if ty.isConstOf ``Nat then solveEq k l r else return none
  | (``Exists, #[_, .lam _ _ body _]) => findSolve (k+1) body
  | _ => return none

structure St where
  unknown : Array String := #[]
  falses : Array String := #[]
  steps : Nat := 0

abbrev M := StateRefT St MetaM

def note (sel : St → Array String) (upd : St → String → St) (e : Expr) : M Unit := do
  if e.hasFVar then return
  let s ← get
  if (sel s).size < 400 && !((sel s).contains "") then
    let str ← if e.approxDepth < 60 then do
        let fmt ← ppExpr e
        pure (String.ofList ((toString fmt).toList.take 3000))
      else pure s!"<big {e.getAppFn.constName?} depth={e.approxDepth}>"
    set (upd s str)

partial def ev (e : Expr) (depth : Nat) : M TV := do
  modify fun s => {s with steps := s.steps + 1}
  let e ← instantiateMVars e
  let e := e.headBeta
  if e.isLet then return ← ev (e.letBody!.instantiate1 e.letValue!) depth
  if e.isMData then return ← ev e.mdataExpr! depth
  match e.getAppFnArgs with
  | (``And, #[p, q]) =>
      let x ← ev p (depth+1)
      if x == .f then return .f
      let y ← ev q (depth+1)
      if y == .f then return .f
      if x == .t && y == .t then return .t
      return .u
  | (``Or, #[p, q]) =>
      let x ← ev p (depth+1)
      if x == .t then return .t
      let y ← ev q (depth+1)
      if y == .t then return .t
      if x == .f && y == .f then return .f
      return .u
  | (``Not, #[p]) =>
      let x ← ev p (depth+1)
      return match x with | .t => .f | .f => .t | .u => .u
  | (``Exists, #[ty, .lam n bt body bi]) =>
    if ty.isConstOf ``Nat then
      if let some v ← (findSolve 0 body : MetaM _) then
        return ← ev (body.instantiate1 (mkNatLit v)) (depth+1)
      let r ← withLocalDeclD n bt fun fv => ev (body.instantiate1 fv) (depth+1)
      if r == .f then return .f
      let r2 ← (tryDecide e : MetaM TV)
      if r2 == .u then note (·.unknown) (fun s x => {s with unknown := s.unknown.push x}) e
      return r2
    let r2 ← (tryDecide e : MetaM TV)
    if r2 == .u then note (·.unknown) (fun s x => {s with unknown := s.unknown.push x}) e
    return r2
  | (``Iff, #[p, q]) =>
      let x ← ev p (depth+1); let y ← ev q (depth+1)
      if x == .u || y == .u then return .u
      return if x == y then .t else .f
  | _ =>
    if e.isArrow then
      let p := e.bindingDomain!
      let q := e.bindingBody!
      let x ← ev p (depth+1)
      if x == .f then return .t
      let y ← ev q (depth+1)
      if y == .t then return .t
      if x == .t && y == .f then return .f
      return .u
    let fn := e.getAppFn
    if let .const n _ := fn then
      if relHeads.contains n then
        let r ← tryDecide e
        if r == .u then note (·.unknown) (fun s x => {s with unknown := s.unknown.push x}) e
        if r == .f && depth < 1000 then note (·.falses) (fun s x => {s with falses := s.falses.push x}) e
        return r
      if let some e' ← unfoldDefinition? e then
        return ← ev e' (depth+1)
    -- exists / forall / other
    let r ← tryDecide e
    if r == .u then note (·.unknown) (fun s x => {s with unknown := s.unknown.push x}) e
    return r

def runRow (a b c : Nat) : MetaM Unit := do
  let e := mkApp3 (mkConst ``RowP) (mkNatLit a) (mkNatLit b) (mkNatLit c)
  let (r, s) ← (ev e 0).run {}
  IO.println s!"ROW {a} {b} {c}: {repr r} steps={s.steps}"
  for x in s.unknown do IO.println s!"  ?? {x}"
end Probe
