import OddParams29
import BinProject28

/-! Strict positive odd deficit: sharpen both room estimates, avoiding
the k=D+3 edge case, then pin the full-width and twin allocations. -/
namespace RectangularH3.Four.Bins

structure PairData (k l m D δ : ℕ) : Prop where
  hm : m=k+2*D+1
  hk : D+3≤k
  hl : D+3≤l
  hl' : l<m
  hd : 0<δ
  hd' : δ≤D
  gap : k*l=m*(D+2)+δ
  slack : 2*δ+l≤3*D+3

namespace PairData
variable {k l m D δ : ℕ} (H : PairData k l m D δ)
include H

theorem pos : 0<l := by have h_aux0 := H.hl;omega
theorem qpos : 1≤m/l := (Nat.le_div_iff_mul_le H.pos).mpr (by have h_aux1 := H.hl';omega)

theorem slack_strict : D+2+δ<k := by
  have hk := H.hk
  have hd := H.hd
  have hg := H.gap
  rw [H.hm] at hg
  have hx : (2*k+1)*δ+(2*D+1)*(D+2)≤(2*D+1)*k := by
    nlinarith only [hg,Nat.mul_le_mul_left k H.slack]
  by_contra! hn
  nlinarith only [hx,Nat.mul_le_mul_left (2*D+1) hn,Nat.mul_le_mul_right δ hk,hd]

/-- Allows the later ordinary test to reserve *either* direct bin:
even an extra unit above ceil((m+1)/(l+1)) leaves D+2 free. -/
theorem opposite_space :
    (m+1) + (D+2)*(l+1) < k*(l+1) := by
  have hk := H.slack_strict
  have hd := H.hd
  have hm := H.hm
  have hw : l+4≤m := by have h_aux2 := H.slack;omega
  nlinarith only [H.gap,Nat.mul_le_mul_right (D+2) hw,hm,hd]

theorem opposite_room (a : ℕ) (ha : a≤(m+1)/(l+1)+2) : a+(D+2) ≤ k+1 := by
  have hz : (m+1)/(l+1)<k-(D+2) := by
    apply (Nat.div_lt_iff_lt_mul (show 0<l+1 by omega)).mpr
    rw [Nat.sub_mul]
    have h_aux3 := H.opposite_space
    omega
  have h_aux4 := H.hk
  omega

theorem nondiv : 0<m%l := by
  by_contra! h
  have hmod := Nat.mod_add_div m l
  have hl := H.hl
  have hd := H.hd
  have hd' := H.hd'
  have he : l ∣ δ := by
    have hx : l ∣ m := ⟨m/l,by omega⟩
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hx (D+2))).mp (H.gap ▸ dvd_mul_left l k)
  have h_aux5 := Nat.le_of_dvd hd he
  omega

theorem twin_room_one (hq : m/l=1) : 2*δ≤m%l := by
  have h_aux6 := H.hk
  have h_aux7 := H.hm
  have h_aux8 := H.slack
  have hm := Nat.mod_add_div m l
  rw [hq,mul_one] at hm
  omega

theorem twin_room_two (hq : m/l=2) : 2*δ≤l := by
  have h : m<3*l := (Nat.div_lt_iff_lt_mul H.pos).mp (by omega)
  have hk : k≤3*(D+2) := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a:=l)
    rw [H.gap]
    have hdl : δ<l := by have h_aux9 := H.hl;have h_aux10 := H.hd';omega
    nlinarith only [Nat.mul_le_mul_right (D+2) h.le,hdl]
  have hz : 3*D+3≤2*l := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<D+2 by omega)
    have hh := Nat.mul_le_mul_right (l-(D+2)) hk
    have hx : k*l ≤ 3*(D+2)*l - 3*(D+2)*(D+2) + k*(D+2) := by
      rw [Nat.mul_sub,Nat.mul_sub] at hh
      omega
    have hu : 3*(D+2)*(D+2) ≤ 3*(D+2)*l :=
      Nat.mul_le_mul_left _ (by have h_aux11 := H.hl;omega)
    have hxx : k*l+3*(D+2)*(D+2) ≤ 3*(D+2)*l+k*(D+2) := by omega
    have he := H.gap
    rw [H.hm] at he
    nlinarith only [hxx,he,H.hd,Nat.zero_le D, Nat.zero_le (D*D)]
  have h_aux12 := H.slack
  omega

theorem endpoint : start m l (D+2)+1=k := by
  have hu : start m l (D+2)<k := by
    apply (Nat.div_lt_iff_lt_mul H.pos).mpr
    rw [mul_comm (D+2)]
    have h_aux13 := H.gap;have h_aux14 := H.hd;omega
  have hv : k-1≤start m l (D+2) := by
    apply (Nat.le_div_iff_mul_le H.pos).mpr
    rw [Nat.sub_mul,one_mul,mul_comm (D+2)]
    have h_aux15 := H.gap;have h_aux16 := H.hl;have h_aux17 := H.hd';omega
  omega

theorem step (j : ℕ) :
    start m l j+m/l≤start m l (j+1) ∧ start m l (j+1)≤start m l j+m/l+1 := by
  unfold start
  rw [Nat.succ_mul,Nat.add_div H.pos]
  split <;> omega

theorem width_eq (j : ℕ) (hj : j<D+2) :
    width k l m j + start m l j = start m l (j+1)+1 := by
  have h_aux18 := H.endpoint
  have h_aux19 := start_mono m l (show j+1≤D+2 from hj)
  have h_aux20 := H.step j
  have hs := start_mono m l (show j ≤ j+1 by omega)
  unfold width cut
  rw [min_eq_right (by omega),min_eq_right (by omega)]
  omega

theorem sizes (j : ℕ) (hj : j<D+2) :
    m/l+1 ≤ width k l m j ∧ width k l m j≤m/l+2 := by
  have h_aux21 := H.width_eq j hj
  have h_aux22 := H.step j
  omega

#print axioms slack_strict
#print axioms opposite_room
#print axioms nondiv
#print axioms twin_room_one
#print axioms twin_room_two
#print axioms endpoint
#print axioms sizes
end PairData
end RectangularH3.Four.Bins
