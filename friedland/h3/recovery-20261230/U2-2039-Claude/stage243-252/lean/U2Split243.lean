import U2Split222
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
open Pack77
variable {P Q K l d e x m s : ℕ} {I J:Type}
variable {n y:ℕ}
namespace Tight

def block (P n l:ℕ):=min (P-3) (P*n/l)
theorem blockPrice (hn:n≤l) (hl:0<l):
    P*n≤block P n l*l+3*l:=by
  have w:P*n<(P*n/l+1)*l:=(Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at w
  unfold block
  by_cases h:P-3≤P*n/l
  · rw [min_eq_left h]
    have v:=Nat.mul_le_mul_right l (show P≤P-3+3 by omega)
    rw [Nat.add_mul] at v
    exact (Nat.mul_le_mul_left _ hn).trans v
  rw [min_eq_right (by omega)]
  omega

theorem blockRank (hp:l<P) (hx:x≤block P n l):
    x*l≤Abound x l P n:=by
  have w:=le_trans hx (min_le_left _ _)
  have v:=le_trans hx (min_le_right _ _)
  by_cases hl:l=0
  · simp [hl]
  have z:= (Nat.le_div_iff_mul_le (by omega : 0<l)).mp v
  by_cases hx0:x=0
  · simp [hx0]
  unfold Abound
  rw [if_neg (by omega)]
  split
  · rw [min_eq_left (show x≤n by omega),min_eq_left hp.le]
  apply le_min z
  rw [min_eq_left w,Nat.mul_comm x l]
  exact Nat.mul_le_mul_left _ (le_max_right _ _)

theorem lower (hp:l<P) (hq:l<Q) (hd:d+1≤l) (he:e+1≤l) (K:ℕ):
    min (K*l) (P*(d+1)+Q*(e+1)-6*l)≤J87 P d Q e K l:=by
  let A:=block P (d+1) l
  let B:=block Q (e+1) l
  let t:=min K A
  have ta:t≤A:=min_le_right _ _
  have tk:t≤K:=min_le_left _ _
  have x:=blockRank hp ta
  have y:min (K-t) B*l≤Abound (K-t) l Q (e+1):=by
    by_cases h:K-t≤B
    · rw [min_eq_left h]
      exact blockRank hq h
    rw [min_eq_right (by omega)]
    have u:B≤K-t:=by omega
    by_cases b0:B=0
    · simp [b0]
    have b:B≤Q-3:=min_le_left _ _
    have z:= (Nat.le_div_iff_mul_le (by omega : 0<l)).mp
      (show B≤Q*(e+1)/l from min_le_right _ _)
    unfold Abound
    rw [if_neg (by omega)]
    split
    · rw [min_eq_left (by omega),min_eq_left hq.le]
      exact Nat.mul_le_mul_right _ u
    apply le_min z
    rw [Nat.mul_comm B l]
    exact Nat.mul_le_mul_left _ (le_max_of_le_right (le_min u b))
  have z:t*l+min (K-t) B*l≤J87 P d Q e K l:=by
    unfold J87
    apply le_max_of_le_left
    apply le_max_of_le_left
    exact (Nat.add_le_add x y).trans (Finset.le_sup
      (f:=fun v=>Abound v l P (d+1)+Abound (K-v) l Q (e+1))
      (Finset.mem_range.mpr (by omega : t<K+1)))
  apply le_trans _ z
  by_cases h:K-t≤B
  · rw [min_eq_left h,←Nat.add_mul,Nat.add_sub_of_le tk]
    exact min_le_left _ _
  have ha:P*(d+1)≤A*l+3*l:=blockPrice hd (by omega)
  have hb:Q*(e+1)≤B*l+3*l:=blockPrice he (by omega)
  have eq:t=A:=by unfold t at *;omega
  rw [min_eq_right (by omega : B≤K-t),eq]
  omega

#print axioms lower
end Tight
end
end RectangularH3.U2Jan
