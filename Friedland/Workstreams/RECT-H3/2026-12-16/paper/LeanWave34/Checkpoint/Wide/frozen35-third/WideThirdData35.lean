import WideRecord29

/-! Exact marked cores at rational denominator three.
A/B permutations and C splits are the inductive constructors of Route.
The elaborator is only a term emitter, not a trusted rank oracle. -/
namespace RectangularH3.Wide29.Third35
open SplitRoute25

abbrev Good (p r a w y : Nat) : Prop :=
  2≤a ∧ a%3=r ∧ a≤max 13 (2*p/3+1)+2 ∧ 3≤w ∧ 3*w≤2*p+10 ∧ p+3≤3*w ∧
  (3*a-p)*w=p*(a-2)+3*(p+y) ∧ p≤3*a

def Entry (p r : Nat) : Prop :=
  ∃ a w y, Good p r a w y ∧ Route a 3 w p 0 y 0

inductive Rows : List (Nat × Nat) → Prop where
  | nil : Rows []
  | cons (a p : Nat) (l : List (Nat × Nat)) (r : Entry a p) (rs : Rows l) :
      Rows ((a,p) :: l)

theorem Rows.one {l : List (Nat × Nat)} (rs : Rows l) {a p : Nat}
    (h : (a,p) ∈ l) : Entry a p := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a' p' l r _ ih =>
    rcases List.mem_cons.mp h with h|h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact r
    exact ih h

theorem make_row (p r a w y : Nat)
    (h : decide (Good p r a w y)=true)
    (g : Route a 3 w p 0 y 0) : Entry p r :=
  ⟨a,w,y,of_decide_eq_true h,g⟩

open Lean Lean.Elab Lean.Elab.Tactic

elab "anchor_three_35 " s:str : tactic => do
  let mut nodes : Array Expr := #[]
  let nat := mkConst ``Nat
  let item := mkApp2 (mkConst ``Prod [Level.zero,Level.zero]) nat nat
  let mut tail := mkApp (mkConst ``List.nil [Level.zero]) item
  let mut proof := mkConst ``Rows.nil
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
      let recp := mkAppN (mkConst ``make_row) (x ++ #[ok,get 6])
      proof := mkAppN (mkConst ``Rows.cons) #[x[0]!,x[1]!,tail,recp,proof]
      tail := mkApp3 (mkConst ``List.cons [Level.zero]) item entry tail
    | _ => throwError "unknown split instruction"
  let g ← getMainGoal
  g.assign proof
  replaceMainGoal []

#print axioms Rows.one
#print axioms make_row
end RectangularH3.Wide29.Third35
