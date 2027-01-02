import U2Defined78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2300000
variable {a b c t n z : ℕ} {T:Table}
variable {U:Fin a → Submodule ℂ (C b)}
namespace Assembly
variable (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n)
    (Y:Matrix (Fin n) (Fin b) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (v:Fin n → ℂ) (i:Fin a)

theorem back_addr (i:Fin a) : (i.val+(a-1))%a=(prev59 i).val := by
  by_cases e:i.val=0
  · simp only [prev59,e,Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [prev59,if_neg e]
  omega

def Addresses (hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val) :=
  (∀ j:Fin ((site (instanceTable a b t) z i.val)).P, (E i).pair.right.keep (.inl j)=u ⟨i,Fin.castLE hp j⟩) ∧
  (∀ j:Fin ((site (instanceTable a b t) z i.val)).q, ∃ y:Fin (((instanceTable a b t)).M (prev59 i).val),
    (E i).pair.right.keep (.inr (.inl j))=u ⟨prev59 i,y⟩ ∧
    y.val=p (instanceTable a b t) z (prev59 i).val+CentralPlan.e (instanceTable a b t) z (prev59 i).val+j.val) ∧
  (∀ j:Fin ((site (instanceTable a b t) z i.val)).f, ∃ y:Fin (((instanceTable a b t)).M (prev59 i).val),
    (E i).pair.right.keep (.inr (.inr (.inl j)))=u ⟨prev59 i,y⟩ ∧
    y.val=p (instanceTable a b t) z (prev59 i).val ∧ CentralPlan.e (instanceTable a b t) z (prev59 i).val=1)

theorem positions (slots:SlotsOf (instanceTable a b t) a n u) (lay:Layout (instanceTable a b t) a b c n z i.val (E i)) :
    ∃ hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val, Addresses u E i hp := by
  obtain ⟨w,o,ho,eq⟩:=lay.1
  have adr:=addresses w o ho
  have hp:((site (instanceTable a b t) z i.val)).P≤((instanceTable a b t)).M i.val := (w.split _ i.isLt).symm ▸ Nat.le_add_right _ _
  let j:=prev59 i
  have s:((instanceTable a b t)).M j.val=p (instanceTable a b t) z j.val+CentralPlan.e (instanceTable a b t) z j.val+q (instanceTable a b t) z j.val:=w.split _ j.isLt
  refine ⟨hp,?_,?_,?_⟩
  · intro y
    apply Fin.ext
    rw [eq,adr.2.2.2.1,slots]
    simp [addr]
  · intro k
    have bound:k.val<q (instanceTable a b t) z j.val:=k.isLt
    let y:Fin (((instanceTable a b t)).M j.val):=⟨p (instanceTable a b t) z j.val+CentralPlan.e (instanceTable a b t) z j.val+k.val,by omega⟩
    refine ⟨y,?_,rfl⟩
    apply Fin.ext
    rw [eq,adr.2.2.2.2.1,slots]
    unfold addr
    rw [Nat.zero_add,Nat.mod_eq_of_lt (prev59 i).isLt,back_addr]
    rfl
  intro k
  have bound:k.val<CentralPlan.e (instanceTable a b t) z j.val:=k.isLt
  have flag:CentralPlan.e (instanceTable a b t) z j.val≤1:=by unfold CentralPlan.e;split <;> omega
  have zk:k.val=0:=by omega
  let y:Fin (((instanceTable a b t)).M j.val):=⟨p (instanceTable a b t) z j.val,by omega⟩
  refine ⟨y,?_,rfl,show CentralPlan.e (instanceTable a b t) z j.val=1 by omega⟩
  apply Fin.ext
  rw [eq,adr.2.2.2.2.2.1,slots]
  unfold addr
  rw [Nat.zero_add,Nat.mod_eq_of_lt (prev59 i).isLt,back_addr,zk,Nat.add_zero]
  rfl

#print axioms positions
end Assembly
end
end RectangularH3.U2Jan.High77
