import Target

/-! Exact initial integer gates of PROJECTIVE_COVER. No floor endpoint
is inferred from real arithmetic or a range search. -/
namespace RectangularH3.Projective
open scoped Nat

/-- At the first format following BRAID_WINDOW (and everywhere above),
s=floor(E/L) lies in 2..15 and 3s+1 ≤ a. A sharp bound before dropping
the term 2(a−2) is retained. -/
theorem projective_window {a b c : ℕ} (ha : 25 ≤ a) (ha' : a ≤ 47)
    (hb : 4*a ≤ b) (hc : L a b + b < c) (hE : 3*b < deficit a b c) :
    let s := deficit a b c / L a b
    2 ≤ s ∧ s ≤ 15 ∧ 3*s+1 ≤ a ∧ (L a b+c)*s ≤ a*b ∧
      (3*b+2*(a-2))*s < a*b := by
  let s := deficit a b c / L a b
  have hl : 0 < L a b := by unfold L; omega
  have hg : 0 < L a b+c := by omega
  have hd : a+b+c-2 = L a b+c := by unfold L; omega
  have hr : a*b*c ≤ (L a b+c)*expected a b c := by
    unfold expected
    rw [hd]
    exact (_root_.ceilDiv_le_iff_le_mul hg).mp le_rfl
  have hs : 2 ≤ s := by
    apply (Nat.le_div_iff_mul_le hl).mpr
    unfold L
    omega
  have hcost : (L a b+c)*s ≤ a*b := by
    apply Nat.le_of_mul_le_mul_right _ hl
    have hv : s*L a b + expected a b c ≤ a*b := by
      have hq : s*L a b ≤ deficit a b c := Nat.div_mul_le_self _ _
      unfold deficit at hq hE
      omega
    have hm := Nat.mul_le_mul_left (L a b+c) hv
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_mul (L a b) c (a*b),Nat.mul_comm (L a b) (a*b),
      Nat.mul_comm c (a*b)] at hm
    omega
  have hsharp : (3*b+2*(a-2))*s < a*b :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by unfold L at *; omega) (by omega : 0 < s)) hcost
  have h3 : 3*s < a := by
    suffices ht : (3*s)*b < a*b from Nat.lt_of_mul_lt_mul_right ht
    rw [Nat.mul_right_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right s (Nat.le_add_right _ _)) hsharp
  exact ⟨hs,by omega,by omega,hcost,hsharp⟩

#print axioms projective_window
end RectangularH3.Projective
