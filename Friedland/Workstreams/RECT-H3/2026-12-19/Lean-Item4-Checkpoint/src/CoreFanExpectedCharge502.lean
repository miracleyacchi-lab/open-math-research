import Target

namespace RectangularH3.FortyEight.SmallWide
open scoped Nat

/-- Arithmetic identities for the literal expected rank, without
changing the official rounding or choosing an independent charge. -/
theorem expected_charge502 {a b c : ℕ} (ha : 4≤a) (hab : a≤b) :
    let r := expected a b c
    let E := deficit a b c
    E+r=a*b ∧ (r*L a b-c*E)+c*E=r*L a b := by
  let r := expected a b c
  let d := a+b+c-2
  have hD : 0<d := by dsimp [d]; omega
  have hC : c≤d := by dsimp [d]; omega
  have hR : r≤a*b := by
    apply (ceilDiv_le_iff_le_mul hD).mpr
    calc
      a*b*c ≤ (a*b)*d := Nat.mul_le_mul_left _ hC
      _ = d*(a*b) := Nat.mul_comm _ _
  let E := deficit a b c
  have hE : E+r=a*b := Nat.sub_add_cancel hR
  have hRaw : a*b*c≤d*r := (ceilDiv_le_iff_le_mul hD).mp (show r≤r from le_rfl)
  have hd : d=L a b+c := by unfold d L; omega
  have hZ : c*E≤r*L a b := by
    rw [hd,← hE,Nat.add_mul,Nat.add_mul,Nat.mul_comm E c,Nat.mul_comm r c] at hRaw
    have h := (Nat.add_le_add_iff_right.mp hRaw)
    rwa [Nat.mul_comm (L a b) r] at h
  exact ⟨hE,Nat.sub_add_cancel hZ⟩

#print axioms expected_charge502
end RectangularH3.FortyEight.SmallWide
