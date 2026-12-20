import SharedSpineActualCase3aDefect
import PlateauEndpoint

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap
open scoped Nat

/-- The two numerical charge inputs refer to the literal quotient of the
selected marks. The slack is derived from the same expected-rank ceiling. -/
theorem actual_case3a_defect_and_slack {a b c : ℕ} (hs : Strict a b c) :
    let r := expected a b c
    ∀ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
      (U : Fin r → Submodule ℂ (Vel a b)),
      finrank ℂ (radialSpan x y) = r → ¬ GridSpan a b c r →
      let E := deficit a b c
      let R := radialSpan x y
      let V i := LinearMap.range ((R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
      let W := LinearMap.range (projectedMovingArm z (fun i => (V i).subtype))
      let ν := finrank ℂ W.dualAnnihilator
      let σ := r*L a b-c*E
      finrank ℂ (Pair a b ⧸ R) = E ∧ 0 < ν ∧ ν + finrank ℂ W = c*E ∧ r*L a b = c*E+σ := by
  dsimp only
  intro x y z U hr hn
  let r := expected a b c
  let E := deficit a b c
  have hab := hs.ordered₁
  have ha := hs.first
  have hc := hs.ordered₂
  have hR := Submodule.finrank_quotient_add_finrank (radialSpan x y)
  have hA : finrank ℂ (Pair a b) = a*b := by simp [Pair,Module.finrank_pi_fintype,Finset.sum_const]
  rw [hA,hr] at hR
  have hE : finrank ℂ (Pair a b ⧸ radialSpan x y) = E := by
    change _ = a*b-r
    omega
  have hd : a+b+c-2 = L a b+c := by unfold L; omega
  have hden : 0 < L a b + c := by omega
  have hCeil : r = (a*b*c ⌈/⌉ (L a b+c)) := by
    unfold r expected
    rw [hd]
  have hle : a*b*c ≤ (L a b+c)*r :=
    (ceilDiv_le_iff_le_mul hden).mp (by rw [← hCeil])
  have hprod : c*(a*b) ≤ r*L a b+c*r := by
    rw [mul_comm c (a*b)]
    simpa only [add_mul,mul_comm (L a b) r] using hle
  have hSlack : c*E ≤ r*L a b := by
    change c*(a*b-r) ≤ _
    rw [Nat.mul_sub_left_distrib]
    omega
  have hNo := actual_case3a_defect_of_no_grid x y z U hE hn
  exact ⟨hE,hNo.1,hNo.2,(Nat.add_sub_of_le hSlack).symm⟩

#print axioms actual_case3a_defect_and_slack
end RectangularH3.SharedSpine.Literal
