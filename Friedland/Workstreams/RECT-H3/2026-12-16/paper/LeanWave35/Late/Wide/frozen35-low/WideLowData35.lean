import WideRecord29

/-! Small first axes: an explicit anchor or a checked, shorter strip.
The short-strip test checks the exact critical ceiling rather than a
contiguous-range assumption. -/
namespace RectangularH3.Wide29.Low35
open SplitRoute25

def rank (a b c : Nat) := (a*b*c+(a+b+c-2)-1)/(a+b+c-2)

abbrev Saved (a b c : Nat) : Prop :=
  b∣rank a b c ∨
  (a=4 ∧ b=4 ∧ c=8) ∨ (a=5 ∧ b=6 ∧ c=16) ∨
  (a=6 ∧ b=7 ∧ c=8) ∨ (a=7 ∧ b=14 ∧ c=60)

def strips (q a p w : Nat) : Bool :=
  (List.range w).all fun b =>
    if a≤b then
      (List.range ((a-1)*(b-1))).all fun c =>
        decide (b<c → q*rank a b c=p*c → Saved a b c)
    else true

abbrev Good (q a p i w y : Nat) : Prop :=
  2≤i ∧ i%q=a%q ∧ i≤a ∧ q≤w ∧ p+q≤q*w ∧ p≤q*i ∧
  (q*i-p)*w=p*(i-2)+q*(p+y) ∧ strips q a p w=true

def Entry (q a p : Nat) : Prop :=
  ∃ i w y, Good q a p i w y ∧ Route i q w p 0 y 0

inductive Rows (q : Nat) : List (Nat × Nat) → Prop where
  | nil : Rows q []
  | cons (p r : Nat) (l : List (Nat × Nat)) (t : Entry q p r) (rs : Rows q l) :
      Rows q ((p,r) :: l)

theorem Rows.one {q : Nat} {l : List (Nat × Nat)} (rs : Rows q l) {a p : Nat}
    (h : (a,p) ∈ l) : Entry q a p := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a' p' l t _ ih =>
    rcases List.mem_cons.mp h with h|h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact t
    exact ih h

theorem make_row (q a p i w y : Nat)
    (h : decide (Good q a p i w y)=true)
    (g : Route i q w p 0 y 0) : Entry q a p :=
  ⟨i,w,y,of_decide_eq_true h,g⟩

open Lean Lean.Elab Lean.Elab.Tactic

elab "low_rows_35 " n:num s:str : tactic => do
  let mut nodes : Array Expr := #[]
  let nat := mkConst ``Nat
  let item := mkApp2 (mkConst ``Prod [Level.zero,Level.zero]) nat nat
  let mut tail := mkApp (mkConst ``List.nil [Level.zero]) item
  let q := mkRawNatLit n.getNat
  let mut proof := mkApp (mkConst ``Rows.nil) q
  let ok := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``true)
  let pair := fun a b => mkApp4 (mkConst ``Prod.mk [Level.zero,Level.zero]) nat nat a b
  for line in s.getString.splitOn "\n" do
    if line.isEmpty then continue
    let mut args : Array Nat := #[]
    for part in line.splitOn " " do
      let some x := part.toNat? | throwError "invalid split instruction"
      args := args.push x
    let nums (n : Nat) := (args.extract 1 (n+1)).map mkRawNatLit
    let code := args[0]!
    let get (i : Nat) := nodes[args[i]!]!
    match code with
    | 0 => nodes := nodes.push (mkConst ``Route.owner)
    | 1 => nodes := nodes.push (mkConst ``Route.arm)
    | 2 => nodes := nodes.push (mkConst ``Route.two)
    | 3 => nodes := nodes.push (mkApp (mkConst ``Route.small) (mkConst ``inverse_check))
    | 4 => nodes := nodes.push (mkApp (mkAppN (mkConst ``Route.ab) (nums 7)) (get 8))
    | 5 => nodes := nodes.push (mkApp (mkAppN (mkConst ``Route.bc) (nums 7)) (get 8))
    | 6 => nodes := nodes.push (mkApp2 (mkAppN (mkConst ``Route.split) (nums 11)) (get 12) (get 13))
    | 7 =>
      let x := nums 5
      let entry := pair x[0]! x[1]!
      let recp := mkAppN (mkConst ``make_row) (#[q] ++ x ++ #[ok,get 6])
      proof := mkAppN (mkConst ``Rows.cons) #[q,x[0]!,x[1]!,tail,recp,proof]
      tail := mkApp3 (mkConst ``List.cons [Level.zero]) item entry tail
    | _ => throwError "unknown split instruction"
  let g ← getMainGoal
  g.assign proof
  replaceMainGoal []

#print axioms Rows.one
#print axioms make_row
end RectangularH3.Wide29.Low35
