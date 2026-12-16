import WideRecord29

/-! Split-tree format for the three interlocking pieces of an exact
diagonal ramp. Ordinary Nat.equalities and genuine Route constructors
are checked inside Lean for every record. -/
namespace RectangularH3.Wide29.RampData
open SplitRoute25

abbrev Good (q p r a w y u v : Nat) : Prop :=
  2≤a ∧ a%q=r ∧ q*a≤2*p+q*q ∧ q≤w ∧ q*w+3≤3*p ∧ p+q≤q*w ∧ p≤q*a ∧
  q*a*w+2*p=p*(a+q+w)+q*y ∧ u+3*p=2*q*a ∧ v+2*p=q*w+2*q

def Entry (q p r : Nat) : Prop :=
  ∃ a w y u v, Good q p r a w y u v ∧
    Route a q w p 0 y 0 ∧ Route a q (3*q) 0 (q*q) u p ∧
    Route (2*q) q (w+3*q) (q*q) p v 0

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

theorem make_row (q p r a w y u v : Nat)
    (h : decide (Good q p r a w y u v)=true)
    (g : Route a q w p 0 y 0) (f : Route a q (3*q) 0 (q*q) u p)
    (m : Route (2*q) q (w+3*q) (q*q) p v 0) : Entry q p r :=
  ⟨a,w,y,u,v,of_decide_eq_true h,g,f,m⟩

open Lean Lean.Elab Lean.Elab.Tactic

elab "ramp_rows_35 " n:num s:str : tactic => do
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
      let x := nums 7
      let entry := pair x[0]! x[1]!
      let recp := mkAppN (mkConst ``make_row) (#[q] ++ x ++ #[ok,get 8,get 9,get 10])
      proof := mkAppN (mkConst ``Rows.cons) #[q,x[0]!,x[1]!,tail,recp,proof]
      tail := mkApp3 (mkConst ``List.cons [Level.zero]) item entry tail
    | _ => throwError "unknown split instruction"
  let g ← getMainGoal
  g.assign proof
  replaceMainGoal []

#print axioms Rows.one
#print axioms make_row
end RectangularH3.Wide29.RampData
