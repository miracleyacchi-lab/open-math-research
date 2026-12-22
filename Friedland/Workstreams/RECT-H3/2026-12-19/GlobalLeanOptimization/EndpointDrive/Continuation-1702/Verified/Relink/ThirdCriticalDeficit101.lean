import Lean.Elab.Tactic.Omega

namespace RectangularH3.EarlyTransport46

/-- At (c=a+b+1), this is definitionally the original ceiling rank:
Mathlib's natural ceiling division is `(N+D-1)/D`. -/
def thirdCritical101 (a b : Nat) : Nat :=
  (a*b*(a+b+1)+(a+b+(a+b+1)-2)-1)/(a+b+(a+b+1)-2)

/-- The exact critical deficit is strictly greater than a quarter of aL.
Uses only the natural quotient remainder bound. -/
theorem third_quarter_deficit101 {a b : Nat} (ha : 116≤a) (hab : a≤b) :
    a*(a+b-2)<4*(a*b-thirdCritical101 a b) := by
  let L := a+b-2
  let c := a+b+1
  let D := 2*L+3
  let p := a*b
  let R := thirdCritical101 a b
  have hDc : D=c+L := by dsimp [D,c,L]; omega
  have hD : 0<D := by dsimp [D]; omega
  have hden : a+b+c-2=D := by dsimp [c,D,L]; omega
  have hR : R=(p*c+D-1)/D := by simp only [R,thirdCritical101,p,←hden,c]
  have hRmul : R*D≤p*c+D-1 := by rw [hR]; exact Nat.div_mul_le_self _ _
  have hRD : R*D<p*c+D := by omega
  have hpc : p*c≤p*D := Nat.mul_le_mul_left _ (by omega)
  have hRp : R≤p := by
    rw [hR]
    have hh : p*c+D-1<(p+1)*D := by rw [Nat.add_mul,Nat.one_mul]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr hh)
  have hbigL : 12≤L := by dsimp [L]; omega
  have hfourD : 4*D≤a*L := by
    calc
      _ = 8*L+12 := by rw [show D=2*L+3 from rfl,Nat.mul_add,←Nat.mul_assoc]
      _ ≤ 9*L := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  let x := 2*(b-a)+1
  have hx : D+x=4*b := by dsimp [D,L,x]; omega
  have hseries : a*L*D+(a*L)*x=4*p*L := by
    rw [←Nat.mul_add,hx]
    dsimp only [p]
    ac_rfl
  have hxlarge : a*L ≤ (a*L)*x := by
    have h1 : 1≤x := by dsimp [x]; omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a*L) h1
  have hbound : a*L*D+4*(p*c+D)≤4*p*D := by
    have htotal : 4*p*D=4*(p*c)+4*p*L := by
      rw [hDc,Nat.mul_add,Nat.mul_assoc 4 p c]
    omega
  have hupper : (a*L+4*R)*D < (4*p)*D := calc
    _ = a*L*D+4*(R*D) := by rw [Nat.add_mul,Nat.mul_assoc 4 R D]
    _ < a*L*D+4*(p*c+D) := by omega
    _ ≤ _ := hbound
  have hf : a*L+4*R < 4*p := Nat.lt_of_mul_lt_mul_right hupper
  change a*L < 4*(p-R)
  omega

#print axioms third_quarter_deficit101
end RectangularH3.EarlyTransport46
