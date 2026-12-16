import Mathlib.Tactic.Ring

/-! Group an arbitrary charge n into groups of m and singletons.
A single m with j≤2m and m≤s fits every rounding loss through
δ=js. No congruence on n, b or δ is needed. -/
namespace RectangularH3.Wide29.Forest39.Many
variable {s j A R n c b δ h r m x t : ℕ}

theorem hard_credit (hj : 2≤j) (hr : R+j*s+δ=A*b) (bill : j*c+n≤R)
    (fund : A*δ≤j*n) (loss : j*r≤(n+δ)*(j*s+δ)) :
    δ*c+r≤n*(b+s) := by
  have price : j*(δ*c)+δ*(n+j*s+δ)≤j*n*b := by
    calc
      _ = δ*(j*c+n+j*s+δ) := by ring
      _ ≤ δ*(R+j*s+δ) := Nat.mul_le_mul_left _ (by omega)
      _ = A*δ*b := by rw [hr];ring
      _ ≤ _ := Nat.mul_le_mul_right _ fund
  apply Nat.le_of_mul_le_mul_left _ (show 0<j by omega)
  have p : j*(δ*c+r)+(n+δ)*(j*s+δ)=
      j*(δ*c)+δ*(n+j*s+δ)+j*r+j*n*s := by ring
  rw [show j*(n*(b+s))=j*n*b+j*n*s by ring]
  omega

theorem rent (hu : δ≤j*s) (hm : j≤2*m) (ht : t≤s) (split : x*m+t=n) :
    j*((x+t)*δ)≤(n+δ)*(j*s+δ) := by
  have f : j*x≤2*n := by
    have a := Nat.mul_le_mul_right x hm
    rw [Nat.mul_assoc,Nat.mul_comm m x] at a
    omega
  calc
    _ = j*x*δ+j*t*δ := by ring
    _ ≤ 2*n*δ+j*s*δ := Nat.add_le_add (Nat.mul_le_mul_right _ f)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
    _ = n*(δ+δ)+δ*(j*s) := by ring
    _ ≤ n*(j*s+δ)+δ*(j*s+δ) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right hu _))
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    _ = _ := by ring

theorem group_height (hj : 2≤j) (hd : 1≤δ) (hu : δ≤j*s)
    (hm : j≤2*m) (ht : t≤s) (split : x*m+t=n)
    (hr : R+j*s+δ=A*b) (bill : j*c+n≤R) (fund : A*δ≤j*n) :
    c≤x*(m*(b+s)/δ)+t*((b+s)/δ) := by
  have left := Nat.mod_lt (m*(b+s)) (show 0<δ by omega)
  have right := Nat.mod_lt (b+s) (show 0<δ by omega)
  have z := hard_credit hj hr bill fund (rent hu hm ht split)
  have face : n*(b+s)=δ*(x*(m*(b+s)/δ)+t*((b+s)/δ))+
      (x*((m*(b+s))%δ)+t*((b+s)%δ)) := by
    calc
      _ = x*(m*(b+s))+t*(b+s) := by rw [←split];ring
      _ = x*((m*(b+s))%δ+δ*(m*(b+s)/δ))+t*((b+s)%δ+δ*((b+s)/δ)) := by
        rw [Nat.mod_add_div,Nat.mod_add_div]
      _ = _ := by ring
  have e := Nat.add_le_add (Nat.mul_le_mul_left x left.le) (Nat.mul_le_mul_left t right.le)
  rw [←Nat.add_mul] at e
  exact Nat.le_of_mul_le_mul_left (by omega :
    δ*c≤δ*(x*(m*(b+s)/δ)+t*((b+s)/δ))) hd

#print axioms hard_credit
#print axioms rent
#print axioms group_height
end RectangularH3.Wide29.Forest39.Many
