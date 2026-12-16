import NineSplitRoute25
import PacketLowerAtlas

/-! A compact emitter for AOP split derivations.  Every transition is
a constructor of the earlier inductive Route. This tactic only builds
a proof term; the kernel checks each child, the glue arithmetic, and
the typed root list. Numeric search is not an oracle. -/
namespace RectangularH3.SplitBatch27
open SplitRoute25 Packet.Atlas

def Routed (z : Nat) : Prop :=
  let a := z%32
  let b := z/32%128
  let c := z/4096
  Route a b c (rank a b c) 0 0 0

inductive Batch : List Nat → Prop where
  | empty : Batch []
  | cons (z : Nat) (tail : List Nat) (p : Routed z) (t : Batch tail) :
      Batch (z :: tail)

theorem Batch.one {l : List Nat} (H : Batch l) {z : Nat} (h : z ∈ l) :
    Routed z := by
  induction H with
  | empty => exact False.elim (List.not_mem_nil h)
  | cons _ _ p _ ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact p
    exact ih h

open Lean Lean.Elab Lean.Elab.Tactic

/-- Opcodes: 0–3 the four leaves, 4–5 the coordinate swaps, 6 the
binary join, 7 the addition of a verified zero-arm result to the list. -/
elab "split_batch_proof " s:str : tactic => do
  let mut nodes : Array Expr := #[]
  let mut tail := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
  let mut proof := mkConst ``Batch.empty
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
      let hd := mkRawNatLit (args[1]!+32*args[2]!+4096*args[3]!)
      proof := mkApp4 (mkConst ``Batch.cons) hd tail (get 4) proof
      tail := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) hd tail
    | _ => throwError "unknown split instruction"
  let g ← getMainGoal
  g.assign proof
  replaceMainGoal []

#print axioms Batch.one
end RectangularH3.SplitBatch27
