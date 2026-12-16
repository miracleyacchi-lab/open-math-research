import WideBand34

/-! Width-free mixed B/C arms when one reduced side is at most a. -/
namespace RectangularH3.Wide29.Poles
open Split26
variable {a b c d D p y k q : ℕ}

theorem bounded_tail (hb : 0<b) (hba : b≤a) (hd : d≤b)
    (hl : b≤D) (hp : D+p=a*b) (hr : b≤p) (hy : D*d≤b*y) :
    NatRealized a b d 0 0 y p := by
  have hq : D/b*b+D%b=D := by rw [Nat.mul_comm,Nat.div_add_mod]
  exact bounded_band hb hba hd (Nat.div_pos hl hb) (Nat.mod_lt D hb)
    (by rw [hq,hp]) hr (by rw [hq];exact hy)

/-- Full stable band, with arbitrary c and no residue-class table. -/
theorem arm_band (hb : 0<b) (hba : b≤a) (hl : b≤D)
    (hp : D+p=a*b) (hr : b≤p) (hy : D*c≤b*y) :
    NatRealized a b c 0 0 y p := by
  have H : NatRealized a b b 0 0 D p :=
    bounded_tail hb hba le_rfl hl hp hr (Nat.mul_comm D b).le
  have tile (i : ℕ) : NatRealized a b (b*i) 0 0 (D*i) p := by
    induction i with
    | zero => exact emptyC ..
    | succ i ih =>
      rw [Nat.mul_succ,Nat.mul_succ]
      exact pure_join ih H
  let n := c/b
  let d := c%b
  have he : b*n+d=c := Nat.div_add_mod c b
  have hQ : b*(D*n)+D*d=D*c := by rw [←he,Nat.mul_add];ring
  have hN : D*n≤y :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans (hQ.le.trans hy)) hb
  have h₀ : D*d≤b*(y-D*n) := by rw [Nat.mul_sub];omega
  have G := bounded_tail hb hba (Nat.mod_lt c hb).le hl hp hr h₀
  have J := pure_join (tile n) G
  rwa [he,Nat.add_sub_of_le hN] at J

theorem arm_general (ha : 2≤a) (hb : 0<b) (hba : b≤a)
    (hr : b≤p) (hc : c≤y) (hy : a*b*c≤b*y+c*p) :
    NatRealized a b c 0 0 y p := by
  by_cases h : (a-1)*b≤p
  · have hi : b+(a-1)*b=a*b := by
      rw [Nat.add_comm,←Nat.succ_mul,Nat.succ_eq_add_one,show a-1+1=a by omega]
    have hj : b≤(a-1)*b := Nat.le_mul_of_pos_left b (by omega)
    exact extraZ (arm_band hb hba le_rfl hi hj (Nat.mul_le_mul_left b hc)) h
  have hi : (a-1)*b+b=a*b := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,show a-1+1=a by omega]
  have hy' : (a*b-p)*c≤b*y := by rw [Nat.sub_mul,Nat.mul_comm p c];omega
  exact arm_band hb hba (by omega) (by omega) hr hy'

/-- It suffices that the width after canceling a common divisor of
the width and the C-arm count is at most a. The original b and c
can both be arbitrarily large. -/
theorem arm_reduced (ha : 2≤a) (hq : 0<q) (hqa : q≤a)
    (hr : q≤p) (hc : c≤y) (hy : a*q*c≤q*y+c*p) (k : ℕ) :
    NatRealized a (q*k) c 0 0 y (p*k) :=
  pure_cross (arm_general ha hq hqa hr hc hy) k

theorem arm_square (hb : 0<b) (hba : b≤a)
    (hp : b≤p) (hy : b≤y) (he : y+p=a*b) :
    NatRealized a b b 0 0 y p :=
  arm_band hb hba hy he hp (Nat.mul_comm y b).le

#print axioms bounded_tail
#print axioms arm_band
#print axioms arm_general
#print axioms arm_reduced
#print axioms arm_square
end RectangularH3.Wide29.Poles
