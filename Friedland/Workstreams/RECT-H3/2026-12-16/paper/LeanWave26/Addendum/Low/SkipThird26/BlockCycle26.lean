import TailActualGrid
import FlexThree

/-! Drop one cyclic shift.  The bucket immediately preceding the
diagonal is never carried.  This preserves TWO representatives of its
colour, enough both to own a marked pair and to send a singleton. -/
namespace RectangularH3.OneSided.Many.TailActual.Skip
noncomputable section
open Fin.NatCast

variable {m n : ℕ} [NeZero m]

def jump (hm : 2≤m) (i : Fin n) : Fin m :=
  ⟨i.val%(m-1), by have := Nat.mod_lt i.val (by omega : 0<m-1); omega⟩

def roll (hm : 2≤m) (i : Fin n) : Fin m ≃ Fin m :=
  Equiv.addLeft (jump hm i)

theorem avoid (hm : 2≤m) (i : Fin n) (j : Fin m) :
    roll hm i j ≠ Offset.prev m j := by
  intro e
  have eq : jump hm i = (⟨m-1,by omega⟩ : Fin m) :=
    add_right_cancel (show jump hm i+j=(⟨m-1,by omega⟩ : Fin m)+j from e)
  have v := congrArg Fin.val eq
  change i.val%(m-1)=m-1 at v
  have := Nat.mod_lt i.val (by omega : 0<m-1)
  omega

omit [NeZero m] in
theorem fit (hm : 2≤m) (h : m≤2*n) (i : Fin n) :
    m*(i.val/(m-1)+1)≤2*n := by
  let q := i.val/(m-1)
  have hq : (m-1)*q ≤ i.val := Nat.mul_div_le i.val (m-1)
  have hi := i.isLt
  change m*(q+1)≤2*n
  by_cases z : q=0
  · simpa [z] using h
  have hpos : 1≤q := Nat.pos_of_ne_zero z
  have he : m-1+1=m := by omega
  have main : (m-1+1)*(q+1) ≤ 2*((m-1)*q+1) := by
    have aux : ∀ x y : ℕ, (x+1+1)*(y+1+1)≤2*((x+1)*(y+1)+1) := by
      intro x y; nlinarith
    have hm' : m-1=m-2+1 := by omega
    have hq' : q=q-1+1 := by omega
    simpa only [←hm',←hq'] using aux (m-2) (q-1)
  rw [he] at main
  exact main.trans (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (hq.trans_lt hi)))

def pos (hm : 2≤m) (h : m≤2*n) (j : Fin m) (i : Fin n) : Fin (2*n) :=
  ⟨m*(i.val/(m-1))+(roll hm i j).val, by
    have e := fit hm h i
    rw [mul_add,mul_one] at e
    have := (roll hm i j).isLt
    omega⟩

theorem pos_mod (hm : 2≤m) (h : m≤2*n) (j : Fin m) (i : Fin n) :
    ((pos hm h j i).val : Fin m)=roll hm i j := by
  apply Fin.ext
  rw [Fin.val_natCast]
  exact (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt (roll hm i j).isLt)

theorem pos_inj (hm : 2≤m) (h : m≤2*n) (j : Fin m) : Function.Injective (pos hm h j) := by
  intro i v e
  have ee : roll hm i j=roll hm v j := by rw [←pos_mod hm h,←pos_mod hm h j v,e]
  have ej : jump hm i=jump hm v := add_right_cancel (show jump hm i+j=jump hm v+j from ee)
  have ev := congrArg Fin.val e
  change m*(i.val/(m-1))+(roll hm i j).val=m*(v.val/(m-1))+(roll hm v j).val at ev
  rw [ee] at ev
  have er := congrArg Fin.val ej
  change i.val%(m-1)=v.val%(m-1) at er
  have eq := Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (Nat.add_right_cancel ev)
  apply Fin.ext
  calc
    i.val = _ := (Nat.mod_add_div i.val (m-1)).symm
    _ = v.val := by rw [er,eq,Nat.mod_add_div]

#print axioms avoid
#print axioms fit
#print axioms pos_inj
end
end RectangularH3.OneSided.Many.TailActual.Skip
