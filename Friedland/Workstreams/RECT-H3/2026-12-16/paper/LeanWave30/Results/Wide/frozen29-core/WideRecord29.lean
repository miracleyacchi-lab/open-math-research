import NineSplitRoute25
import Lean.Elab.Tactic.Omega

/-! Checked AOP data for rational-density charts. No numerical rank test
is trusted. The emitter constructs only applications of the inductive
split constructors and closed arithmetic proof terms. -/
namespace RectangularH3.Wide29
open SplitRoute25

def Seed (a q p v t h : Nat) : Prop :=
  ∃ w y : Nat, w%q=h ∧ (q*a-p)*w ≤ p*(a+v-2) ∧
    p*(a+q*t-2)+q*y < (q*a-p)*w+q ∧ Route a (q*t) w (p*t) 0 y 0

def SeedList (a q p v t : Nat) : Prop := ∀ h : Nat, h<q → Seed a q p v t h

def Record (a q p v : Nat) : Prop :=
  ∃ m : Nat, 0<m ∧ q*(m*(m-1))≤v ∧ SeedList a q p v m ∧ SeedList a q p v (m+1)

abbrev Rate := Nat × Nat × Nat × Nat
inductive Records : List Rate → Prop where
  | nil : Records []
  | cons (a q p v : Nat) (l : List Rate) (r : Record a q p v) (rs : Records l) :
      Records ((a,q,p,v) :: l)

theorem Records.one {l : List Rate} (rs : Records l) {a q p v : Nat}
    (h : (a,q,p,v) ∈ l) : Record a q p v := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a' q' p' v' l r _ ih =>
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact r
    exact ih h

theorem Records.append {x y : List Rate} (rx : Records x) (ry : Records y) :
    Records (x ++ y) := by
  induction rx with
  | nil => exact ry
  | cons a q p v l r _ ih => exact .cons a q p v _ r ih

theorem make_seed (a q p v t h w y : Nat)
    (he : decide (w%q=h ∧ (q*a-p)*w ≤ p*(a+v-2) ∧
      p*(a+q*t-2)+q*y < (q*a-p)*w+q) = true)
    (r : Route a (q*t) w (p*t) 0 y 0) : Seed a q p v t h :=
  let H := of_decide_eq_true he
  ⟨w,y,H.1,H.2.1,H.2.2,r⟩

theorem seeds2 (a p v t : Nat) (h0 : Seed a 2 p v t 0) (h1 : Seed a 2 p v t 1) :
    SeedList a 2 p v t := by
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact h0
  · exact h1

theorem seeds3 (a p v t : Nat) (h0 : Seed a 3 p v t 0) (h1 : Seed a 3 p v t 1)
    (h2 : Seed a 3 p v t 2) : SeedList a 3 p v t := by
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

theorem make_record (a q p v m : Nat)
    (he : decide (0<m ∧ q*(m*(m-1))≤v) = true)
    (x : SeedList a q p v m) (y : SeedList a q p v (m+1)) :
    Record a q p v :=
  let H := of_decide_eq_true he
  ⟨m,H.1,H.2,x,y⟩

open Lean Lean.Elab Lean.Elab.Tactic

elab "density_proof_29 " s:str : tactic => do
  let mut nodes : Array Expr := #[]
  let mut tail := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Rate)
  let mut proof := mkConst ``Records.nil
  let ok := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``true)
  let pair := fun a b t => mkApp4 (mkConst ``Prod.mk [Level.zero,Level.zero]) (mkConst ``Nat) t a b
  let prod := fun t => mkApp2 (mkConst ``Prod [Level.zero,Level.zero]) (mkConst ``Nat) t
  let nat := mkConst ``Nat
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
      let q := args[2]!
      unless q == 2 || q == 3 do throwError "invalid denominator"
      let mut recp := mkApp (mkAppN (mkConst ``make_record) (nums 5)) ok
      let aqpv := nums 4
      for dt in [0:2] do
        let t := mkRawNatLit (args[5]! + dt)
        let choice := if q == 2 then ``seeds2 else ``seeds3
        let mut p := mkApp4 (mkConst choice) aqpv[0]! aqpv[2]! aqpv[3]! t
        for h in [0:q] do
          let i := 6+3*(dt*q+h)
          let seed := mkAppN (mkConst ``make_seed)
            (aqpv ++ #[t,mkRawNatLit h,mkRawNatLit args[i]!,mkRawNatLit args[i+1]!,ok,get (i+2)])
          p := mkApp p seed
        recp := mkApp recp p
      let entry := pair aqpv[0]! (pair aqpv[1]! (pair aqpv[2]! aqpv[3]! nat) (prod nat)) (prod (prod nat))
      proof := mkAppN (mkConst ``Records.cons) (aqpv ++ #[tail,recp,proof])
      tail := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Rate) entry tail
    | _ => throwError "unknown split instruction"
  let g ← getMainGoal
  g.assign proof
  replaceMainGoal []

#print axioms Records.one
#print axioms make_record
end RectangularH3.Wide29
