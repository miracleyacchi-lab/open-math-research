import Root782
namespace RectangularH3.Upper.Ridge.Fine
open Backwards107
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 135000
variable {s j a b c l e : ℕ}

theorem left784 (ha:48≤a) (ab:a≤b) (hc:3*L a b≤2*c)
    (big:8*L a b<deficit a b c)
    (bad:¬GridSpan a b c (expected a b c)) :
    let q:=deficit a b c/L a b
    let y:=deficit a b c%L a b
    q*(q-1)+2*min q y≤L a b+10 := by
  have ll:L a b+2=a+b:=by unfold L;omega
  dsimp only
  by_contra! ht
  exact bad (doneGrid ha ab (by omega) ⟨hc,.inr (.inl ht)⟩)

theorem limit784 (hs:8≤s) (ht:s≤21) (lp:106≤l)
    (lo:s*l≤e+72) (hi:e+72<(s+1)*l)
    (left:(e/l)*(e/l-1)+2*min (e/l) (e%l)≤l+10) :
    s*(s-1)≤l+10 ∧ (s*l+s≤e → s*(s+1)≤l+10) := by
  have pos:0<l:=by omega
  have upper:e/l≤s:=by
    have h:=(Nat.div_lt_iff_lt_mul pos).mpr (show e<(s+1)*l by omega);omega
  have lower:s-1≤e/l:=(Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.sub_mul,one_mul];omega)
  have eq:(e/l)*l+e%l=e:=Nat.div_add_mod' _ _
  rcases eq_or_lt_of_le upper with u|u
  · rw [u] at left eq
    refine ⟨by omega,fun wide=>?_⟩
    have rem:s≤e%l:=by omega
    rw [min_eq_left rem,Nat.mul_sub,Nat.mul_one] at left
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have y:e/l=s-1:=by omega
  rw [y] at left eq
  rw [Nat.sub_mul,one_mul] at eq
  have sl:=Nat.mul_le_mul_right l hs
  have z:=Nat.mod_lt e pos
  have rem:s-1≤e%l:=by omega
  rw [min_eq_left rem,show s-1-1=s-2 by omega] at left
  have calc1:(s-1)*(s-2)+2*(s-1)=s*(s-1):=by
    rw [Nat.mul_comm 2,←Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_comm]
  omega

theorem front784 (hs:19≤s) (ht:s≤21) (small:s*(s-1)≤l+10) :
    216≤l ∧ (s+1)*(2*s+5)≤3*l ∧ (s+4)*(s+5)+l/(s-2)+1≤2*l+72 ∧
      (s+3)*(s+4)+l/(s-2)+1+s≤2*l := by
  interval_cases s <;> omega
#print axioms limit784
#print axioms left784
end RectangularH3.Upper.Ridge.Fine
