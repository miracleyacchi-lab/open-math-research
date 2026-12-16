import WidePulse37
import WideWheel37
import WideDual32

/-! Each test is a product of an explicit vector in three rows with
an actual B or C vector. Extract the two shifts and their pulse equations. -/
namespace RectangularH3.Wide29.Pulse
open Split26
open scoped BigOperators
noncomputable section
variable {b c r s : ℕ}

abbrev Labels (m n : ℕ) := Fin m ⊕ Fin n
abbrev Plane (b c : ℕ) := Row (Fin 3) (Fin b) (Fin c) → ℂ

def xb : Labels c s → Fin 3 → ℂ
  | .inl t => ![-root t,0,1]
  | .inr _ => ![0,-3,1]

def zb (hc : 0<c) : Labels c s → Fin c → ℂ
  | .inl t,k => root t^k.val
  | .inr t,k => if k=finRotate c (hit hc t) then 1 else 0

def xc : Labels b r → Fin 3 → ℂ
  | .inl t => ![1,-root t,0]
  | .inr _ => ![0,-2,1]

def yc (hb : 0<b) : Labels b r → Fin b → ℂ
  | .inl t,j => root t^j.val
  | .inr t,j => if j=hit hb t then 1 else 0

def Btest (hc : 0<c) (s : ℕ) (T : Plane b c) : Prop :=
  ∀ (t : Labels c s) j, ∑ k, (∑ i, T (i,j,k)*xb t i)*zb hc t k=0

def Ctest (hb : 0<b) (r : ℕ) (T : Plane b c) : Prop :=
  ∀ (t : Labels b r) k, ∑ j, (∑ i, T (i,j,k)*xc t i)*yc hb t j=0

theorem row_shift {hb : 0<b} {T : Plane b c} (H : Ctest hb r T)
    (j : Fin b) (k : Fin c) : T (0,finRotate b j,k)=T (1,j,k) := by
  refine shift hb (fun u => T (0,u,k)) (fun u => T (1,u,k)) ?_ j
  intro t
  simpa [Fin.sum_univ_three,xc,yc,sub_eq_add_neg] using H (.inl t) k

theorem col_shift {hc : 0<c} {T : Plane b c} (H : Btest hc s T)
    (j : Fin b) (k : Fin c) : T (2,j,finRotate c k)=T (0,j,k) := by
  refine shift hc (fun v => T (2,j,v)) (fun v => T (0,j,v)) ?_ k
  intro t
  simpa [Fin.sum_univ_three,xb,zb,sub_eq_add_neg,add_comm] using H (.inl t) j

theorem row_mark {hb : 0<b} {T : Plane b c} (H : Ctest hb r T)
    (t : Fin r) (k : Fin c) : T (2,hit hb t,k)=2*T (1,hit hb t,k) := by
  have e := H (.inr t) k
  simp [Fin.sum_univ_three,xc,yc,mul_ite] at e
  apply sub_eq_zero.mp
  calc
    _ = -(T (1,hit hb t,k)*2)+T (2,hit hb t,k) := by ring
    _ = 0 := e

theorem col_mark {hc : 0<c} {T : Plane b c} (H : Btest hc s T)
    (j : Fin b) (t : Fin s) :
    T (2,j,finRotate c (hit hc t))=3*T (1,j,finRotate c (hit hc t)) := by
  have e := H (.inr t) j
  simp [Fin.sum_univ_three,xb,zb,mul_ite] at e
  apply sub_eq_zero.mp
  calc
    _ = -(T (1,j,finRotate c (hit hc t))*3)+T (2,j,finRotate c (hit hc t)) := by ring
    _ = 0 := by simpa only [finRotate_apply] using e

#print axioms row_shift
#print axioms col_shift
#print axioms row_mark
#print axioms col_mark
end
end RectangularH3.Wide29.Pulse
