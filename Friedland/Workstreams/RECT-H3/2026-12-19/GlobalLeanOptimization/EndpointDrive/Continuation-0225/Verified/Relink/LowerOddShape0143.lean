import ThirdCyclicShiftPlan102
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
namespace RectangularH3.EarlyTransport46.LowerOdd0143
open scoped BigOperators

abbrev A (h : ℕ) := 2*h+1
abbrev G (h : ℕ) := Fin (A h)
def U {h : ℕ} (i : G h) : ℕ := if i.val%2=0 then 1 else 0
def Iend (h : ℕ) : G h := ⟨2*h, by unfold A; omega⟩
def Ione (h : ℕ) (hh : 3≤h) : G h := ⟨1, by unfold A; omega⟩
def D {h : ℕ} (i : G h) : Fin 2 := if i=Iend h then 1 else 0
def rho (h : ℕ) : G h ≃ G h := (finRotate (A h)).trans (finRotate (A h))

theorem next_val {h : ℕ} (hh : 3≤h) (i : G h) : (finRotate (A h) i).val=(i.val+1)%(A h) := by
  let _ : NeZero (A h) := ⟨by unfold A; omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<A h by unfold A;omega)]

theorem rho_val {h : ℕ} (hh : 3≤h) (i : G h) : (rho h i).val=(i.val+2)%(A h) := by
  simp only [rho,Equiv.trans_apply,next_val hh]
  rw [Nat.mod_add_mod]

theorem rho_legal {h : ℕ} (hh : 3≤h) (i : G h) :
    i≠rho h i ∧ finRotate (A h) i≠rho h i := by
  have hi := i.isLt
  have n1 := next_val hh i
  have n2 := rho_val hh i
  unfold A at hi n1 n2
  have h1 : (i.val+1)%(2*h+1)=if i.val+1<2*h+1 then i.val+1 else i.val+1-(2*h+1) := by
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have h2 : (i.val+2)%(2*h+1)=if i.val+2<2*h+1 then i.val+2 else i.val+2-(2*h+1) := by
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [h1] at n1
  rw [h2] at n2
  constructor
  · intro e
    have he := congrArg Fin.val e
    change i.val=(rho h i).val at he
    rw [n2] at he
    split_ifs at he <;> omega
  · intro e
    have he := congrArg Fin.val e
    change (finRotate (A h) i).val=(rho h i).val at he
    rw [n1,n2] at he
    split_ifs at he <;> omega

theorem rho_end {h : ℕ} (hh : 3≤h) : rho h (Iend h)=Ione h hh := by
  apply Fin.ext
  rw [rho_val hh]
  change (2*h+2)%(2*h+1)=1
  rw [Nat.mod_eq_sub_mod (by omega),show 2*h+2-(2*h+1)=1 by omega,Nat.mod_eq_of_lt (by omega)]

theorem next_end {h : ℕ} (hh : 3≤h) : finRotate (A h) (Iend h)=0 := by
  apply Fin.ext
  rw [next_val hh]
  change (2*h+1)%(2*h+1)=0
  exact Nat.mod_self _

theorem width_pair {h : ℕ} (hh : 3≤h) (i : G h) :
    U i+U (finRotate (A h) i)=1+(D i).val := by
  unfold U D
  by_cases he : i=Iend h
  · subst i
    rw [next_end hh]
    simp [Iend]
  · have hi := i.isLt
    have hn : i.val≠2*h := fun eq => he (Fin.ext eq)
    have ht : i.val+1<A h := by unfold A at *; omega
    rw [if_neg he,next_val hh,Nat.mod_eq_of_lt ht]
    have hz := (show (0:Fin 2).val=0 by rfl)
    rw [hz,Nat.add_zero]
    split_ifs <;> omega

theorem U_le {h : ℕ} (i : G h) : U i≤1 := by unfold U; split_ifs <;> omega

def evenEquiv (h : ℕ) : Fin (h+1) ≃ {g : G h // g.val%2=0} where
  toFun i := ⟨⟨2*i.val,by unfold A; have := i.isLt;omega⟩,by simp⟩
  invFun g := ⟨g.val.val/2,by have := g.val.isLt; unfold A at *;omega⟩
  left_inv i := by apply Fin.ext;change (2*i.val)/2=i.val;omega
  right_inv g := by
    apply Subtype.ext
    apply Fin.ext
    have hg := g.property
    change 2*(g.val.val/2)=g.val.val
    omega

def oddRestEquiv (h : ℕ) : Fin (h-1) ≃ {g : G h // g.val≠1 ∧ g.val%2=1} where
  toFun i := ⟨⟨2*i.val+3,by unfold A; have := i.isLt;omega⟩,by
    change 2*i.val+3≠1 ∧ (2*i.val+3)%2=1
    omega⟩
  invFun g := ⟨(g.val.val-3)/2,by
    have hl := g.val.isLt
    have hg := g.property
    unfold A at hl
    omega⟩
  left_inv i := by apply Fin.ext;change (2*i.val+3-3)/2=i.val;omega
  right_inv g := by
    apply Subtype.ext
    apply Fin.ext
    have hg := g.property
    change 2*((g.val.val-3)/2)+3=g.val.val
    omega

theorem U_total (h : ℕ) : (∑ i : G h,U i)=h+1 := by
  classical
  unfold U
  calc
    _ = ∑ _ : {g : G h // g.val%2=0}, 1 := by
      rw [←Finset.subtype_univ (fun g : G h => g.val%2=0),
        Finset.sum_subtype_eq_sum_filter (fun _ : G h => 1),Finset.sum_filter]
    _ = ∑ _ : Fin (h+1), (1:ℕ) := Fintype.sum_equiv (evenEquiv h).symm _ _ (fun _=>rfl)
    _ = _ := by simp

#print axioms width_pair
#print axioms rho_legal
#print axioms U_total
#print axioms oddRestEquiv
end RectangularH3.EarlyTransport46.LowerOdd0143
