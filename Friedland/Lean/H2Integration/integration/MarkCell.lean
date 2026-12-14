import JumpKernel
import NumericRows

/-! Literal equations of the marked part of a square head. These use the
same three disjoint row kinds as the tangent matrix. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
abbrev Eqn (a h k:Nat) := Fin k × (Fin a ⊕ (Fin h ⊕ Fin h))
abbrev Slot (a h:Nat) := Fin a × Fin h × Fin h
variable {a h k n:Nat}

def cell (seed:Nat) (r:Eqn a h k) (v:Slot a h) : Nat :=
  let y:=Jump.fast seed (r.1.val*h+v.2.1.val)
  let z:=Jump.fast seed (k*h+r.1.val*h+v.2.2.val)
  match r.2 with
  | .inl i => if i=v.1 then y*z%1009 else 0
  | .inr (.inl j) => if j=v.2.1 ∧ v.1.val=r.1.val then z else 0
  | .inr (.inr l) => if l=v.2.2 ∧ v.1.val=r.1.val then y else 0

def agree (seed:Nat) (r:Fin n→Eqn a h k) (v:Fin n→Slot a h) (A:Array Nat) : Prop :=
  ∀ i j, cell seed (r i) (v j) =
    Friedland.Word.Numeric.entry (A[i.val]?.getD 0) j.val

instance (seed:Nat) (r:Fin n→Eqn a h k) (v:Fin n→Slot a h) (A:Array Nat) :
    Decidable (agree seed r v A) := by unfold agree;infer_instance

theorem addresses (hk:2*k*h<2^20) (r:Eqn a h k) (v:Slot a h) :
    r.1.val*h+v.2.1.val+1<2^20 ∧ k*h+r.1.val*h+v.2.2.val+1<2^20 := by
  have ht:=Nat.mul_le_mul_right h r.1.isLt
  change (r.1.val+1)*h≤k*h at ht
  rw [Nat.add_mul,Nat.one_mul] at ht
  rw [Nat.mul_assoc] at hk
  omega
#print axioms addresses
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
