import WideSparse33

/-! Extend arbitrary normalized sparse charts from D=b+u to D=kb+u;
then transpose the bounded residual if the direct residue is too large. -/
namespace RectangularH3.Wide29.Poles
open Split26
variable {a b c p y k u : ℕ}

theorem extraY (g : NatRealized a b c 0 0 y p) {z : ℕ} (hz : y≤z) :
    NatRealized a b c 0 0 z p :=
  realized_ab (extraX (realized_ab g) hz)

theorem extraZ (g : NatRealized a b c 0 0 y p) {z : ℕ} (hz : p≤z) :
    NatRealized a b c 0 0 y z :=
  realized_bc (extraY (realized_bc g) hz)

private theorem y_rows (r b c : ℕ) : NatRealized r b c 0 0 (r*c) 0 := by
  have G : NatRealized 1 b c 0 0 c 0 := by
    induction c with
    | zero => exact emptyC ..
    | succ c ih => exact pure_join ih (pure_one (by simp))
  induction r with
  | zero =>
    rw [Nat.zero_mul]
    exact realized_ab (realized_bc (emptyC ..))
  | succ r ih =>
    rw [Nat.succ_mul]
    exact pure_stack ih G

theorem sparse_band (hb : 0<b) (hk : 0<k) (ha : k+u+1≤a)
    (hp : k*b+u+p=a*b) (hy : (k*b+u)*c≤b*y) :
    NatRealized a b c 0 0 y p := by
  let r := k-1
  have hr : r+1=k := Nat.sub_add_cancel hk
  have hra : r+(a-r)=a := Nat.add_sub_of_le (by omega)
  have hprod : r*b+b=k*b := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,hr]
  have hA : r*b+(a-r)*b=a*b := by rw [←Nat.add_mul,hra]
  have hB : (k*b+u)*c=b*(r*c)+(b+u)*c := by rw [←hprod]; ring
  have h₁ : r*c≤y :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_right (b*(r*c)) ((b+u)*c)).trans
      (hB.ge.trans hy)) hb
  have h₂ : (b+u)*c≤b*(y-r*c) := by rw [Nat.mul_sub];omega
  have g : NatRealized (a-r) b c 0 0 (y-r*c) p :=
    sparse_pure hb (by omega) (by omega) h₂
  have H := pure_stack (y_rows r b c) g
  rwa [hra,Nat.add_sub_of_le h₁,Nat.zero_add] at H

/-- A bounded C residual. If u exceeds the available rows, the dual
charge v=b−u fits after transposition; its width-c remainder is
floor(vc/b), never rounded up. -/
theorem bounded_band (hb : 0<b) (hba : b≤a) (hcb : c≤b) (hk : 0<k)
    (hu : u<b) (hp : k*b+u+p=a*b) (hl : b≤p) (hy : (k*b+u)*c≤b*y) :
    NatRealized a b c 0 0 y p := by
  by_cases hc : c=0
  · subst c;exact emptyC ..
  by_cases hm : k+u+1≤a
  · exact sparse_band hb hk hm hp hy
  let j := a-(k+1)
  let v := b-u
  let w := (v*c)/b
  have hj : k+1<a := by
    by_contra! hh
    have h := Nat.mul_le_mul_right b hh
    rw [Nat.add_mul,Nat.one_mul] at h
    have h₀ : u=0 := by omega
    have h₁ : k+1≤a := Nat.le_of_mul_le_mul_right (by rw [Nat.add_mul,Nat.one_mul];omega) hb
    omega
  have hj' : k+1+j=a := Nat.add_sub_of_le hj.le
  have hv : u+v=b := Nat.add_sub_of_le hu.le
  have hp' : j*b+v=p := by
    have hx : (k+1)*b+j*b=a*b := by rw [←Nat.add_mul,hj']
    rw [Nat.add_mul,Nat.one_mul] at hx
    omega
  have hw : w*b≤v*c := Nat.div_mul_le_self _ _
  have hwv : w≤v := Nat.le_of_mul_le_mul_right
    (hw.trans (Nat.mul_le_mul_left v hcb)) hb
  have hwc : w≤c := Nat.le_of_mul_le_mul_right
    (hw.trans (by rw [Nat.mul_comm c b]; exact Nat.mul_le_mul_right c (by omega))) hb
  have hab : a*c=(k+1)*c+j*c := by rw [←Nat.add_mul,hj']
  have hD : j*c+w≤a*c := by rw [Nat.add_mul,Nat.one_mul] at hab;omega
  have hY : (k+1)*c-y≤w := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    have hx : (k+1)*c*b=(k*b+u)*c+v*c := by
      rw [Nat.mul_right_comm (k+1) c b,Nat.add_mul (k) 1 b,Nat.one_mul,←hv]
      ring
    rw [Nat.sub_mul,hx,Nat.mul_comm y b]
    omega
  have hz : (j*c+w)*b≤c*p := by
    rw [←hp',Nat.add_mul,Nat.mul_add]
    rw [show j*c*b=c*(j*b) by ring,Nat.mul_comm c v]
    omega
  have G : NatRealized a c b 0 0 p (a*c-(j*c+w)) :=
    sparse_band (by omega) (by omega) (by omega) (Nat.add_sub_of_le hD) hz
  exact extraY (realized_bc G) (by omega)

#print axioms sparse_band
#print axioms bounded_band
end RectangularH3.Wide29.Poles
