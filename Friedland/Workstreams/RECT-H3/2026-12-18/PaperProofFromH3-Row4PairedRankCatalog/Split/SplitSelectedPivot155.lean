import SplitPivots153
import ClearedPivot154

namespace RectangularH3.SmallWide.Split154

open RectangularH3.Packet RectangularH3.SmallWide.Split153 Matrix
noncomputable section
variable {a b c r m s d : ℕ}
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)

/-- A paired charge needs only the selected complementary minor,
rather than full spark for every possible label subset. Its raw
un-normalized weights are the actual polynomial adjugate row. -/
theorem donor_charge_from_selected_minor (i : Fin r) (j : Fin m → Fin r)
    (u : Fin s → Fin r) (hu : ∀ l, x (u l)=f i)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (q : QuotientSplit (labels y u) F)
    (E : Fin (b-s) ⊕ Fin d ≃ Fin m) (want : Fin d → ℂ)
    (hdet : ((labels y j*F).submatrix (inPart E) id).det≠0) :
    let det := ((labels y j*F).submatrix (inPart E) id).det
    let w : Fin m → ℂ := det⁻¹ • clearedDonor E (labels y j*F) want
    (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z ∧
      ∀ l,w (outPart E l)=want l := by
  let A := labels y j*F
  let δ := (A.submatrix (inPart E) id).det
  let w : Fin m → ℂ := δ⁻¹ • clearedDonor E A want
  change (∑ l, w l • pivot y z f i (j l)) ∈ tangentRows x y z ∧ _
  constructor
  · apply from_kernel x y z f i j u hu F q w
    change vecMul w A=0
    rw [show w=δ⁻¹ • clearedDonor E A want by rfl,smul_vecMul,clearedDonor_killed,smul_zero]
  · intro l
    change δ⁻¹ * clearedDonor E A want (outPart E l) = want l
    rw [clearedDonor_values]
    change δ⁻¹*(δ*want l)=want l
    rw [← mul_assoc, inv_mul_cancel₀ hdet,one_mul]

#print axioms donor_charge_from_selected_minor
end
end RectangularH3.SmallWide.Split154
