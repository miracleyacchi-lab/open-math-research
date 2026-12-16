import NineSplitRoute25

/-! A refinement of the ordinary split syntax by the additional exact
three-by-three pure arm leaf. The tactic just constructs proof terms. -/
namespace RectangularH3.PureRoute28

inductive Route : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | owner : Route 1 1 1 1 0 0 0
  | arm : Route 1 1 1 0 0 0 1
  | two : Route 1 1 1 0 0 1 1
  | small : Route 2 2 3 0 3 3 0
  | triple : Route 3 3 3 0 0 4 5
  | ab {a b c r x y z : Nat} : Route a b c r x y z → Route b a c r y x z
  | bc {a b c r x y z : Nat} : Route a b c r x y z → Route a c b r x z y
  | split (a b c d r s x p y q z : Nat) :
      Route a b c r x y (z+s) → Route a b d s p q (z+r) →
      Route a b (c+d) (r+s) (x+p) (y+q) z

open Lean Lean.Elab Lean.Elab.Tactic

elab "pure_route_28 " s:str : tactic => do
  let mut nodes : Array Expr := #[]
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
    | 3 => nodes := nodes.push (mkConst ``Route.small)
    | 4 => nodes := nodes.push (mkApp (mkAppN (mkConst ``Route.ab) (nums 7)) (get 8))
    | 5 => nodes := nodes.push (mkApp (mkAppN (mkConst ``Route.bc) (nums 7)) (get 8))
    | 6 => nodes := nodes.push (mkApp2 (mkAppN (mkConst ``Route.split) (nums 11)) (get 12) (get 13))
    | 8 => nodes := nodes.push (mkConst ``Route.triple)
    | _ => throwError "unknown split instruction"
  let goal ← getMainGoal
  goal.assign nodes.back!
  replaceMainGoal []

end RectangularH3.PureRoute28
